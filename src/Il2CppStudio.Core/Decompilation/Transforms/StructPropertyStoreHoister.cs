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
            if (Match(statements[i]) is { } first)
            {
                var last = i;
                while (last + 1 < statements.Count && Match(statements[last + 1]) is { } next && next.Key == first.Key)
                    last++;

                Rewrite(block, statements, i, last, first);
                i = last + 1;
                continue;
            }

            if (MatchInvocation(statements[i]) is { } invFirst)
            {
                var last = i;
                while (last + 1 < statements.Count && MatchInvocation(statements[last + 1]) is { } next && next.Key == invFirst.Key)
                    last++;

                RewriteInvocation(block, statements, i, last, invFirst);
                i = last + 1;
                continue;
            }

            i++;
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
        else
            // No accessible setter and no backing field: keep the store
            // visible as a native statement rather than losing it silently
            // in the local copy.
            block.Statements.InsertAfter(statements[last], VisibleStore(store.Property.ToString(), name));
    }

    /// <summary>
    /// A store into a field of a struct returned by a method call (<c>GetItem(i).x = v</c>) is the same
    /// CS1612 shape with the getter written as a method. When the declaring type has exactly one paired
    /// setter by signature shape — same leading parameters as the getter, the getter's return type as the
    /// trailing parameter, void return — the run of stores goes through a local and is written back once
    /// through that setter. Arguments must be pure so re-evaluating them for the write-back is safe.
    /// </summary>
    private sealed record InvocationStore(
        InvocationExpression Invocation, Expression? ReceiverTarget, IReadOnlyList<AstType> TypeArguments,
        IMethod Getter, IMethod? Setter, string Key, Expression Slot);

    private static InvocationStore? MatchInvocation(Statement statement)
    {
        // Plain and compound stores, plus increment/decrement, into a member
        // chain rooted at a struct-returning call: GetItem(i).x = v,
        // GetItem(i).position.x += v, GetItem(i).x++.
        Expression? left = statement switch
        {
            ExpressionStatement { Expression: AssignmentExpression assign } => assign.Left,
            ExpressionStatement { Expression: UnaryOperatorExpression
                { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } unary }
                => unary.Expression,
            _ => null,
        };
        if (left is null) return null;
        // Walk the member/indexer chain down to the call; the innermost
        // member is the slot whose target is replaced by the local.
        Expression slot = left;
        while (true)
        {
            switch (slot)
            {
                case MemberReferenceExpression { Target: InvocationExpression }:
                case IndexerExpression { Target: InvocationExpression }:
                    goto Found;
                case MemberReferenceExpression mr when mr.Target is not null:
                    slot = mr.Target;
                    break;
                case IndexerExpression ix when ix.Target is not null:
                    slot = ix.Target;
                    break;
                default:
                    return null;
            }
        }
    Found:
        var inv = slot switch
        {
            MemberReferenceExpression mr => (InvocationExpression)mr.Target!,
            IndexerExpression ix => (InvocationExpression)ix.Target!,
            _ => throw new InvalidOperationException(),
        };
        Expression? receiverTarget;
        IReadOnlyList<AstType> typeArguments;
        IMethod? getter;
        switch (inv.Target)
        {
            case MemberReferenceExpression getterRef:
                receiverTarget = getterRef.Target;
                typeArguments = getterRef.TypeArguments.ToList();
                getter = (inv.Annotation<InvocationResolveResult>()?.Member as IMethod)
                    ?? (getterRef.Annotation<MemberResolveResult>()?.Member as IMethod)
                    ?? (getterRef.GetSymbol() as IMethod);
                break;
            case IdentifierExpression idExpr:
                // Implicit-this (or implicit-type, for a static getter) call:
                // the lift prints a bare identifier target.
                receiverTarget = null;
                typeArguments = [];
                getter = (inv.Annotation<InvocationResolveResult>()?.Member as IMethod)
                    ?? (idExpr.Annotation<MemberResolveResult>()?.Member as IMethod)
                    ?? (idExpr.GetSymbol() as IMethod);
                if (getter is null)
                {
                    var enclosingType = statement.Ancestors.OfType<TypeDeclaration>().FirstOrDefault()
                        ?.Annotation<TypeResolveResult>()?.Type?.GetDefinition();
                    getter = enclosingType?.Methods.FirstOrDefault(m =>
                        m.AccessorOwner is null && m.Name == idExpr.Identifier
                        && m.Parameters.Count == inv.Arguments.Count);
                }
                break;
            default:
                return null;
        }
        if (getter is null) return null;
        if (getter.ReturnType.IsReferenceType == true || getter.ReturnType.Kind != TypeKind.Struct) return null;
        if (slot is MemberReferenceExpression fieldAccess)
        {
            switch (fieldAccess.Annotation<MemberResolveResult>()?.Member)
            {
                case IMethod:
                    return null;
                case IProperty { CanSet: false }:
                    return null;
                case IProperty { Setter.Accessibility: not (Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal) }:
                    return null;
            }
        }
        // No name-paired setter: the store still happened natively, so the
        // run hoists through a local and the write-back stays visible as a
        // native statement instead of silently dropping the store (or
        // inventing an unrelated setter call).
        var setter = FindPairedSetter(getter);
        var receiver = receiverTarget is null
            ? (getter.IsStatic ? "type:" + getter.DeclaringTypeDefinition?.FullName : "this")
            : Key(receiverTarget);
        if (receiver is null) return null;
        var argKeys = new List<string>();
        foreach (var arg in inv.Arguments)
        {
            if (!IsPure(arg)) return null;
            argKeys.Add(arg.ToString());
        }
        var typeArgs = string.Join(",", typeArguments.Select(t => t.ToString()));
        var key = $"inv|{receiver}|{getter.DeclaringTypeDefinition?.FullName}.{getter.Name}({string.Join(",", argKeys)})<{typeArgs}>";
        return new InvocationStore(inv, receiverTarget, typeArguments, getter, setter, key, slot);
    }

    private static IMethod? FindPairedSetter(IMethod getter)
    {
        var declaring = getter.DeclaringTypeDefinition;
        if (declaring is null) return null;
        // Signature shape alone does not prove a write-back: an unrelated
        // void method with the same shape would invent a call the native
        // code never made. Require a name pairing — GetX/SetX, the same
        // name overloaded, or the accessor pair of one property.
        static bool NamePaired(IMethod getter, IMethod candidate)
        {
            if (getter.AccessorOwner is not null && getter.AccessorOwner == candidate.AccessorOwner)
                return true;
            if (candidate.Name == getter.Name) return true;
            return getter.Name.StartsWith("Get", StringComparison.Ordinal)
                && candidate.Name == "Set" + getter.Name[3..];
        }
        var candidates = declaring.Methods.Where(m =>
            m != getter
            && NamePaired(getter, m)
            && m.IsStatic == getter.IsStatic
            && m.ReturnType.IsKnownType(KnownTypeCode.Void)
            && m.Parameters.Count == getter.Parameters.Count + 1
            && m.Parameters.Take(getter.Parameters.Count)
                .Zip(getter.Parameters)
                .All(p => TypeShapeEquals(p.First.Type, p.Second.Type))
            && TypeShapeEquals(m.Parameters[^1].Type, getter.ReturnType)
            && m.Accessibility is Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal)
            .ToList();
        return candidates.Count == 1 ? candidates[0] : null;
    }

    private static bool TypeShapeEquals(IType a, IType b) =>
        a.Kind == b.Kind && a.FullName == b.FullName
        && a.TypeArguments.Count == b.TypeArguments.Count
        && a.TypeArguments.Zip(b.TypeArguments).All(p => TypeShapeEquals(p.First, p.Second));

    private static void RewriteInvocation(BlockStatement block, List<Statement> statements, int first, int last, InvocationStore store)
    {
        var name = LocalName(block, store.Getter.ReturnType.Name);
        var type = new TypeSystemAstBuilder().ConvertType(store.Getter.ReturnType);
        var declaration = new VariableDeclarationStatement
        {
            Type = type,
            Variables = { new VariableInitializer(name, (Expression)store.Invocation.Clone()) },
        };

        for (var i = first; i <= last; i++)
        {
            // Each statement in the run matched the same key; re-find its
            // slot (the innermost member/indexer rooted at the call).
            if (MatchInvocation(statements[i]) is { } matched)
            {
                switch (matched.Slot)
                {
                    case MemberReferenceExpression mr: mr.Target = new IdentifierExpression(name); break;
                    case IndexerExpression ix: ix.Target = new IdentifierExpression(name); break;
                }
            }
        }

        block.Statements.InsertBefore(statements[first], declaration);
        Expression setterReceiver = store.ReceiverTarget?.Clone()
            ?? (store.Getter.IsStatic && store.Getter.DeclaringTypeDefinition is { } declaring
                ? new TypeReferenceExpression(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(declaring))
                : new ThisReferenceExpression());
        if (store.Setter is null)
        {
            block.Statements.InsertAfter(statements[last], VisibleStore(store.Invocation.ToString(), name));
            return;
        }
        var setterRef = new MemberReferenceExpression(setterReceiver, store.Setter.Name);
        foreach (var ta in store.TypeArguments)
            setterRef.TypeArguments.Add((AstType)ta.Clone());
        var writeBack = new InvocationExpression(setterRef);
        foreach (var arg in store.Invocation.Arguments)
            writeBack.Arguments.Add((Expression)arg.Clone());
        writeBack.Arguments.Add(new IdentifierExpression(name));
        block.Statements.InsertAfter(statements[last], new ExpressionStatement(writeBack));
    }

    private static ExpressionStatement VisibleStore(string target, string local) =>
        new(new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"),
            new PrimitiveExpression($"store {target} = {local}")));

    private static bool IsPure(Expression? expression) => expression switch
    {
        IdentifierExpression or ThisReferenceExpression or BaseReferenceExpression or PrimitiveExpression => true,
        TypeReferenceExpression => true,
        MemberReferenceExpression mr => mr.TypeArguments.Count == 0 && mr.Target is not null && IsPure(mr.Target),
        CastExpression cast => IsPure(cast.Expression),
        BinaryOperatorExpression binary => IsPure(binary.Left) && IsPure(binary.Right),
        UnaryOperatorExpression unary => IsPure(unary.Expression),
        ParenthesizedExpression paren => IsPure(paren.Expression),
        _ => false,
    };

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

    private static string? TypeKey(AstType? type) => type switch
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
