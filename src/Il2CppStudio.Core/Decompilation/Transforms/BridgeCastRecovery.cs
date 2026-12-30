using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// ILSpy renders an expression it cannot convert to the type a member access needs as a cast through
/// <c>object</c>: <c>(X&lt;…&gt;)(object)expr</c>. It emits that bridge only when its own cast resolution failed
/// (see <c>TranslatedExpression.ConvertTo</c>), never for a cast that exists in the IL, so the pattern is an
/// artifact of the decompiler's type instantiation rather than program behaviour.
/// <para>
/// Occurs for types recovered from IL2CPP metadata — including reference-shared generic instantiations and nested
/// types in generic types — where ILSpy instantiates the generic with <c>System.Object</c>: IL2CPP stores no generic
/// instantiation on the field/method token, so the body's receivers and locals stay correct while the member's
/// declaring type is printed as <c>X&lt;object&gt;</c>. The resulting code is a widening cast between two unrelated
/// instantiations and does not compile (<c>CS0030</c>/<c>CS0266</c>/<c>CS0029</c>).
/// </para>
/// <para>
/// Only casts whose target is a generic instantiation filled entirely with <c>object</c> are candidates, which is the
/// exact shape of the artifact and does not collide with real casts (a <c>castclass</c> in the IL already prints as
/// one cast, and a genuine box-then-cast targets a concrete instantiation). Unwrapping is still context-dependent:
/// when the surrounding assignment, return or argument actually needs the erased instantiation — or the value is
/// only known as <c>object</c> — the explicit cast is the conversion that binds, and removing it strands an
/// <c>object</c> in a typed slot (<c>CS0266</c>). Those casts stay.
/// </para>
/// </summary>
public static class BridgeCastRecovery
{
    /// <summary>Unwraps every artifact bridge cast in <paramref name="tree"/> whose context proves the
    /// cast is not the binding conversion. Returns the number rewritten.</summary>
    public static int Apply(SyntaxTree tree)
    {
        var casts = new List<CastExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is CastExpression c) casts.Add(c);
        });

        Dictionary<string, AstType?>? declaredTypes = null;
        var rewritten = 0;
        foreach (var cast in casts)
        {
            if (cast.Parent is null) continue;
            if (!IsObjectInstantiation(cast.Type)) continue;
            if (UnwrapParens(cast.Expression) is not CastExpression { Type: var bridge } inner) continue;
            if (!IsObjectKeyword(bridge)) continue;
            if (!ContextAllowsUnwrap(cast, inner.Expression, tree, ref declaredTypes)) continue;

            var value = inner.Expression.Detach();
            cast.ReplaceWith(value is IdentifierExpression or MemberReferenceExpression or ThisReferenceExpression
                or InvocationExpression or ObjectCreateExpression or IndexerExpression or PrimitiveExpression
                ? value
                : new ParenthesizedExpression(value));
            rewritten++;
        }
        return rewritten;
    }

    private static bool ContextAllowsUnwrap(
        CastExpression cast, Expression value, SyntaxTree tree,
        ref Dictionary<string, AstType?>? declaredTypes)
    {
        AstNode node = cast;
        while (true)
        {
            switch (node.Parent)
            {
                case ParenthesizedExpression paren:
                    node = paren;
                    continue;
                case ConditionalExpression conditional when node != conditional.Condition:
                    // A branch inherits the conditional's own context.
                    node = conditional;
                    continue;
                case ExpressionStatement:
                    return true;
                case MemberReferenceExpression member when member.Target == node:
                case IndexerExpression indexer when indexer.Target == node:
                    // Receiver position is the artifact's home, unless the
                    // value is only known as object: then the cast is what
                    // makes the member bind at all.
                    return InnerType(value)?.IsKnownType(KnownTypeCode.Object) != true;
                case CastExpression:
                case AsExpression:
                    return true;
                case BinaryOperatorExpression
                    { Operator: BinaryOperatorType.IsPattern or BinaryOperatorType.Equality or BinaryOperatorType.InEquality }:
                    // Equality between unrelated instantiations does not
                    // bind; the bare value compares as itself.
                    return true;
                case AssignmentExpression assignment when assignment.Right == node:
                    return TypedContextAllowsUnwrap(cast, value,
                        DeclaredTypeOf(assignment.Left, tree, ref declaredTypes));
                case VariableInitializer initializer:
                    return TypedContextAllowsUnwrap(cast, value, initializer.Parent switch
                    {
                        VariableDeclarationStatement declaration => declaration.Type,
                        FieldDeclaration field => field.ReturnType,
                        _ => null,
                    });
                case ReturnStatement:
                    return TypedContextAllowsUnwrap(cast, value, EnclosingReturnType(node));
                case NamedArgumentExpression named:
                    return TypedContextAllowsUnwrap(cast, value, ParameterTypeOf(named));
                case InvocationExpression invocation when invocation.Target != node:
                    return TypedContextAllowsUnwrap(cast, value, ParameterTypeOf(invocation, node));
                case ObjectCreateExpression create:
                    return TypedContextAllowsUnwrap(cast, value, ParameterTypeOf(create, node));
                default:
                    // Arithmetic, throw, collection initializers and every
                    // other position: the explicit cast binds as written,
                    // the bare value may not. Keep it without proof.
                    return false;
            }
        }
    }

    private static bool TypedContextAllowsUnwrap(CastExpression cast, Expression value, AstType? required)
    {
        if (required is null)
        {
            // Unknown slot: only the artifact's own signature proves the
            // unwrap — the value already carries a concrete instantiation
            // of the cast's definition, so the erased cast is the odd one out.
            var innerType = InnerType(value);
            return innerType is ParameterizedType parameterized
                && parameterized.Name == HeadName(cast.Type)
                && parameterized.TypeArguments.Any(arg => !arg.IsKnownType(KnownTypeCode.Object));
        }
        if (IsObjectKeyword(required)) return true;
        if (HeadName(required) == HeadName(cast.Type))
        {
            // Same definition: a concrete instantiation wants the bare
            // value; the erased instantiation itself wants the cast. But
            // only when the bare value can bind there: a value known only
            // as object (or as the erased instantiation itself, or as an
            // unrelated known type) needs the explicit cast as its
            // conversion, and unwrapping strands it in the concrete slot
            // (CS1503/CS0266). An unannotated value keeps the prior
            // behaviour: its declaration carries the concrete type.
            if (IsObjectInstantiation(required)
                || Normalized(required) == Normalized(cast.Type))
                return false;
            var known = InnerType(value);
            if (known is null) return true;
            if (known.IsKnownType(KnownTypeCode.Object)) return false;
            if (known is ParameterizedType erased
                && erased.Name == HeadName(cast.Type)
                && erased.TypeArguments.All(arg => arg.IsKnownType(KnownTypeCode.Object)))
                return false;
            return known.Name == HeadName(required)
                || known.GetAllBaseTypes().Any(baseType => baseType.Name == HeadName(required));
        }
        // A different slot type binds the bare value only when the value's
        // own type is that type or derives from it.
        var valueType = InnerType(value);
        return valueType is not null
            && (valueType.Name == HeadName(required)
                || valueType.GetAllBaseTypes().Any(baseType => baseType.Name == HeadName(required)));
    }

    private static IType? InnerType(Expression value)
    {
        value = UnwrapParens(value) ?? value;
        if (value.Annotation<ResolveResult>()?.Type is { } direct)
            return direct;
        if (value.Annotation<LocalResolveResult>()?.Type is { } local)
            return local;
        if (value is InvocationExpression invocation)
            return (invocation.Target.GetSymbol() as IMethod)?.ReturnType;
        // InlinedGetterRestorer replaces backing fields with property reads and strips
        // MemberResolveResult, so resolve unannotated member accesses through their receiver.
        if (value is MemberReferenceExpression member
            && InnerType(member.Target) is { } receiverType)
        {
            return receiverType.GetProperties(p => p.Name == member.MemberName).FirstOrDefault()?.ReturnType
                ?? receiverType.GetFields(f => f.Name == member.MemberName).FirstOrDefault()?.ReturnType;
        }
        return null;
    }

    private static AstType? DeclaredTypeOf(
        Expression left, SyntaxTree tree, ref Dictionary<string, AstType?>? declaredTypes)
    {
        var name = UnwrapParens(left) switch
        {
            IdentifierExpression identifier => identifier.Identifier,
            MemberReferenceExpression member => member.MemberName,
            _ => null,
        };
        if (name is null) return null;
        declaredTypes ??= CollectDeclaredTypes(tree);
        return declaredTypes.GetValueOrDefault(name);
    }

    private static Dictionary<string, AstType?> CollectDeclaredTypes(SyntaxTree tree)
    {
        var declared = new Dictionary<string, AstType?>(StringComparer.Ordinal);
        void Record(string name, AstType type)
        {
            if (declared.TryGetValue(name, out var existing))
            {
                if (existing is not null && Normalized(existing) != Normalized(type))
                    declared[name] = null;
            }
            else
            {
                declared[name] = type;
            }
        }
        AstWalk.ForEachNode(tree, node =>
        {
            switch (node)
            {
                case VariableDeclarationStatement declaration:
                    foreach (var variable in declaration.Variables) Record(variable.Name, declaration.Type);
                    break;
                case FieldDeclaration field:
                    foreach (var variable in field.Variables) Record(variable.Name, field.ReturnType);
                    break;
                case ParameterDeclaration parameter:
                    if (parameter.Name is not null && parameter.Type is not null) Record(parameter.Name, parameter.Type);
                    break;
            }
        });
        return declared;
    }

    private static AstType? EnclosingReturnType(AstNode node)
    {
        for (var parent = node.Parent; parent is not null; parent = parent.Parent)
        {
            switch (parent)
            {
                case MethodDeclaration method:
                    return method.ReturnType;
                case LocalFunctionDeclarationStatement localFunction:
                    return localFunction.Declaration.ReturnType;
                case LambdaExpression:
                case AnonymousMethodExpression:
                    return null;
            }
        }
        return null;
    }

    private static bool IsErasedObjectInstantiation(IType? type) =>
        type is ParameterizedType { TypeArguments.Count: > 0 } parameterized
        && parameterized.TypeArguments.All(arg => arg.IsKnownType(KnownTypeCode.Object));

    private static AstType? ParameterTypeOrNull(IMethod method, int? index, string? namedParameter)
    {
        var fallback = namedParameter is not null
            ? method.Parameters.FirstOrDefault(p => p.Name == namedParameter)
            : index is { } idx && idx < method.Parameters.Count ? method.Parameters[idx] : null;
        return fallback is null
            ? null
            : new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(fallback.Type);
    }

    private static AstType? ResolveReceiverParameterType(
        InvocationExpression invocation, IMethod method, int? index, string? namedParameter)
    {
        if (method.IsStatic || !IsErasedObjectInstantiation(method.DeclaringType))
            return ParameterTypeOrNull(method, index, namedParameter);
        if (invocation.Target is not MemberReferenceExpression member)
            return ParameterTypeOrNull(method, index, namedParameter);
        var receiverType = InnerType(member.Target);
        if (receiverType is null || receiverType.IsKnownType(KnownTypeCode.Object)
            || IsErasedObjectInstantiation(receiverType))
            return ParameterTypeOrNull(method, index, namedParameter);
        var matches = receiverType
            .GetMethods(m => !m.IsStatic && m.Name == method.Name
                && m.Parameters.Count == invocation.Arguments.Count)
            .ToList();
        if (matches.Count > 0)
        {
            IType? agreed = null;
            foreach (var match in matches)
            {
                var p = namedParameter is not null
                    ? match.Parameters.FirstOrDefault(x => x.Name == namedParameter)
                    : index is { } i && i < match.Parameters.Count ? match.Parameters[i] : null;
                if (p is null) { agreed = null; break; }
                if (agreed is null) agreed = p.Type;
                else if (!agreed.Equals(p.Type)) { agreed = null; break; }
            }
            if (agreed is not null)
                return new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(agreed);
        }
        // Receiver is concrete and does not derive from the erased declaring type
        // (a derived event type over a concrete instantiation, say, against the
        // erased one): do not force the erased declaring type's parameter onto
        // the call site.
        if (!receiverType.Equals(method.DeclaringType)
            && !receiverType.GetAllBaseTypes().Any(b => b.Equals(method.DeclaringType)))
            return null;
        return ParameterTypeOrNull(method, index, namedParameter);
    }

    private static AstType? ParameterTypeOf(NamedArgumentExpression named)
    {
        if (named.Parent is InvocationExpression invocation)
        {
            var invMethod = invocation.Target.GetSymbol() as IMethod
                ?? invocation.Annotation<InvocationResolveResult>()?.Member as IMethod;
            if (invMethod is not null && !invMethod.IsStatic && IsErasedObjectInstantiation(invMethod.DeclaringType))
                return ResolveReceiverParameterType(invocation, invMethod, null, named.Name);
            var invParam = invMethod?.Parameters.FirstOrDefault(p => p.Name == named.Name);
            return invParam is null
                ? null
                : new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(invParam.Type);
        }
        var ctorMethod = (named.Parent as ObjectCreateExpression)?.GetSymbol() as IMethod;
        var parameter = ctorMethod?.Parameters.FirstOrDefault(p => p.Name == named.Name);
        return parameter is null
            ? null
            : new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(parameter.Type);
    }

    private static AstType? ParameterTypeOf(InvocationExpression invocation, AstNode argument)
    {
        var method = invocation.Target.GetSymbol() as IMethod
            ?? invocation.Annotation<InvocationResolveResult>()?.Member as IMethod;
        if (method is not null && !method.IsStatic && IsErasedObjectInstantiation(method.DeclaringType))
        {
            var index = invocation.Arguments.TakeWhile(a => a != argument).Count();
            return ResolveReceiverParameterType(invocation, method, index, null);
        }
        return ParameterTypeAt(method, invocation.Arguments, argument);
    }

    private static AstType? ParameterTypeOf(ObjectCreateExpression create, AstNode argument) =>
        ParameterTypeAt(create.GetSymbol() as IMethod, create.Arguments, argument);

    private static AstType? ParameterTypeAt(IMethod? method, AstNodeCollection<Expression> arguments, AstNode argument)
    {
        if (method is null) return null;
        var index = arguments.TakeWhile(a => a != argument).Count();
        if (index >= method.Parameters.Count) return null;
        return new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(method.Parameters[index].Type);
    }

    private static string? HeadName(AstType type) => type switch
    {
        SimpleType simple => simple.Identifier,
        MemberType member => member.MemberName,
        PrimitiveType primitive => primitive.Keyword,
        _ => null,
    };

    private static string Normalized(AstType type) =>
        type.ToString().Replace("global::", "", StringComparison.Ordinal).Replace(" ", "", StringComparison.Ordinal);

    /// <summary>True when the type is a generic instantiation whose every type argument is <c>object</c>.</summary>
    private static bool IsObjectInstantiation(AstType type)
    {
        var sawArguments = false;
        return AllArgumentsAreObject(type, ref sawArguments) && sawArguments;
    }

    private static bool AllArgumentsAreObject(AstType type, ref bool sawArguments)
    {
        switch (type)
        {
            case MemberType mt:
                if (!AllArgumentsAreObject(mt.Target, ref sawArguments)) return false;
                if (mt.TypeArguments.Count == 0) return true;
                sawArguments = true;
                foreach (var arg in mt.TypeArguments)
                    if (!IsObjectKeyword(arg)) return false;
                return true;
            case SimpleType st:
                if (st.TypeArguments.Count == 0) return true;
                sawArguments = true;
                foreach (var arg in st.TypeArguments)
                    if (!IsObjectKeyword(arg)) return false;
                return true;
            default:
                return false;
        }
    }

    private static bool IsObjectKeyword(AstType type) => type switch
    {
        PrimitiveType { Keyword: "object" or "Object" } => true,
        // ILSpy keeps an unresolved type argument as an unnamed SimpleType, which its printer renders as object.
        SimpleType { TypeArguments.Count: 0 } st => st.Identifier is "object" or "Object" or "",
        _ => false,
    };

    private static Expression? UnwrapParens(Expression expression) =>
        expression is ParenthesizedExpression p ? UnwrapParens(p.Expression) : expression;
}
