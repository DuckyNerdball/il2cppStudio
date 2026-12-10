using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A lifted body may store into a field of a struct that a property returns, e.g.
/// <c>movement.MoveDirection.x = v</c>. That is CS1612: the property yields a copy, not a variable. When the
/// property is settable, the run of stores is redirected through a local and written back once:
/// <c>Vector3 moveDirection = movement.MoveDirection; moveDirection.x = v; movement.MoveDirection = moveDirection;</c>.
/// </summary>
internal static class StructPropertyStoreHoister
{
    public static void Apply(SyntaxTree tree)
    {
        if (!AstWalk.ScanFlags(tree).HasBodies) return;
        foreach (var block in AstWalk.Collect<BlockStatement>(tree)) Hoist(block);
    }

    private static void Hoist(BlockStatement block)
    {
        RedirectToBackingField(block);
        var statements = block.Statements.ToList();
        var i = 0;
        while (i < statements.Count)
        {
            var first = Match(statements[i]);
            if (first is null)
            {
                i++;
                continue;
            }

            var last = i;
            while (last + 1 < statements.Count && Match(statements[last + 1]) is { } next && next.Key == first.Key)
                last++;

            Rewrite(block, statements, i, last, first);
            i = last + 1;
        }
    }

    /// <summary>
    /// A store through a struct property that has no accessible setter is still a store into the property's storage when
    /// the decompiled declaring type shows that storage: the compiler-generated <c>_Prop_k__BackingField</c>. Writing
    /// through the field is the same write, and is a variable.
    /// </summary>
    private static void RedirectToBackingField(BlockStatement block)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is not ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: MemberReferenceExpression prop } } })
                continue;
            IProperty? member = prop.Annotation<ResolveResult>() switch
            {
                InvocationResolveResult i => (i.Member as IMethod)?.AccessorOwner as IProperty,
                MemberResolveResult m => m.Member as IProperty,
                _ => null,
            };
            member ??= PropertyOf(prop);
            if (member is null || member.ReturnType.Kind != TypeKind.Struct) continue;
            if (member.CanSet && member.Setter.Accessibility is Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal)
                continue;   // the write-back path in Hoist handles it
            if (BackingField(member) is not { } field) continue;
            prop.MemberName = field.Name;
        }
    }

    private static IField? BackingField(IProperty property)
    {
        var type = property.DeclaringTypeDefinition;
        if (type is null) return null;
        foreach (var name in new[] { "_" + property.Name + "_k__BackingField", "<" + property.Name + ">k__BackingField" })
            foreach (var field in type.Fields)
                if (field.Name == name && field.ReturnType.Equals(property.ReturnType)) return field;
        return null;
    }

    private sealed record Store(MemberReferenceExpression FieldAccess, MemberReferenceExpression Property, IProperty Member, string Key);

    private static Store? Match(Statement statement)
    {
        if (statement is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign })
            return null;
        if (assign.Left is not MemberReferenceExpression { Target: MemberReferenceExpression prop } fieldAccess) return null;
        if (PropertyOf(prop) is not { } member) return null;
        if (member.ReturnType.IsReferenceType == true || member.ReturnType.Kind != TypeKind.Struct) return null;
        if (!CanWriteBack(member))
        {
            // A setter call on a getter-only struct result acts on a copy. Unity's module structs, for
            // example, use the copied receiver to reach the original object.
            if (member.CanSet || PropertyOf(fieldAccess) is not { } setter || !CanWriteBack(setter)) return null;
        }
        // The stored member must be a field or an assignable property of that struct value, not a method.
        switch (fieldAccess.Annotation<MemberResolveResult>()?.Member)
        {
            case IMethod:
                return null;
            case IProperty { CanSet: false }:
                return null;
            case IProperty { Setter.Accessibility: not (Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal) }:
                return null;
        }
        if (Key(prop.Target) is not { } receiver || Key(prop) is not { } key) return null;
        return new Store(fieldAccess, prop, member, key + "|" + receiver);
    }

    /// <summary>
    /// The property behind a converted accessor call: <c>RewriteMemberCalls</c> turns <c>get_X()</c> into <c>x.X</c>
    /// but keeps the accessor's invocation result, and a kept member reference carries a plain member result.
    /// </summary>
    private static IProperty? PropertyOf(MemberReferenceExpression expression)
    {
        var resolved = expression.Annotation<ResolveResult>();
        if (resolved is MemberResolveResult member) return member.Member as IProperty ?? ByName(expression);
        if (resolved is InvocationResolveResult invocation)
            return (invocation.Member as IMethod)?.AccessorOwner as IProperty ?? ByName(expression);
        return ByName(expression);
    }

    private static IProperty? ByName(MemberReferenceExpression expression) =>
        expression.Target?.Annotation<ResolveResult>()?.Type.GetDefinition()?.GetProperties(
            p => p.Name == expression.MemberName && p.Parameters.Count == 0).FirstOrDefault();

    private static void Rewrite(BlockStatement block, List<Statement> statements, int first, int last, Store store)
    {
        var name = LocalName(block, store.Member.Name);
        var type = new TypeSystemAstBuilder().ConvertType(store.Member.ReturnType);
        var declaration = new VariableDeclarationStatement
        {
            Type = type,
            Variables = { new VariableInitializer(name, store.Property.Clone()) },
        };

        for (var i = first; i <= last; i++)
            ((MemberReferenceExpression)((AssignmentExpression)((ExpressionStatement)statements[i]).Expression).Left).Target
                = new IdentifierExpression(name);

        block.Statements.InsertBefore(statements[first], declaration);
        if (CanWriteBack(store.Member))
            block.Statements.InsertAfter(statements[last],
                new ExpressionStatement(new AssignmentExpression(store.Property.Clone(), new IdentifierExpression(name))));
    }

    private static bool CanWriteBack(IProperty member) => member.CanSet
        && member.Setter.Accessibility is Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal;

    private static string LocalName(BlockStatement block, string propertyName)
    {
        var taken = new HashSet<string>(StringComparer.Ordinal);
        var scope = block.Ancestors.OfType<MethodDeclaration>().FirstOrDefault() ?? (AstNode)block;
        AstWalk.ForEachNode(scope, n =>
        {
            switch (n)
            {
                case IdentifierExpression id: taken.Add(id.Identifier); break;
                case VariableDeclarationStatement vds:
                    foreach (var v in vds.Variables) taken.Add(v.Name);
                    break;
            }
        });

        var baseName = propertyName.Length == 0 ? "value" : char.ToLowerInvariant(propertyName[0]) + propertyName[1..];
        var name = baseName;
        for (var n = 2; taken.Contains(name); n++) name = baseName + n;
        return name;
    }

    /// <summary>
    /// A stable textual key for a side-effect-free receiver chain, or null when the chain cannot be re-evaluated
    /// safely (calls, indexers, assignments) or compared reliably.
    /// </summary>
    private static string? Key(Expression? expression) => expression switch
    {
        null => null,
        IdentifierExpression id => "id:" + id.Identifier,
        ThisReferenceExpression => "this",
        BaseReferenceExpression => "base",
        ParenthesizedExpression paren => Key(paren.Expression),
        TypeReferenceExpression { Type: { } t } => "type:" + TypeKey(t),
        MemberReferenceExpression mr => Key(mr.Target) is { } target && mr.TypeArguments.Count == 0
            ? target + "." + mr.MemberName
            : null,
        _ => null,
    };

    private static string TypeKey(AstType? type) => type switch
    {
        PrimitiveType p => p.Keyword,
        SimpleType s => s.Identifier,
        MemberType m => TypeKey(m.Target) + "." + m.MemberName,
        ComposedType c => TypeKey(c.BaseType) + new string('*', c.PointerRank)
            + (c.HasNullableSpecifier ? "?" : "")
            + string.Concat(c.ArraySpecifiers.Select(_ => "[]")),
        _ => "",
    };
}
