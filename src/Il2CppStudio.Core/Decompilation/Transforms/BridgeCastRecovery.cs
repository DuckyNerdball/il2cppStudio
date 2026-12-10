using ICSharpCode.Decompiler.CSharp.Syntax;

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
/// Only casts whose target is a generic instantiation filled entirely with <c>object</c> are unwrapped, which is the
/// exact shape of the artifact and does not collide with real casts (a <c>castclass</c> in the IL already prints as
/// one cast, and a genuine box-then-cast targets a concrete instantiation).
/// </para>
/// </summary>
public static class BridgeCastRecovery
{
    /// <summary>Unwraps every artifact bridge cast in <paramref name="tree"/>. Returns the number rewritten.</summary>
    public static int Apply(SyntaxTree tree)
    {
        var casts = new List<CastExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is CastExpression c) casts.Add(c);
        });

        var rewritten = 0;
        foreach (var cast in casts)
        {
            if (cast.Parent is null) continue;
            if (!IsObjectInstantiation(cast.Type)) continue;
            if (UnwrapParens(cast.Expression) is not CastExpression { Type: var bridge } inner) continue;
            if (!IsObjectKeyword(bridge)) continue;

            var value = inner.Expression.Detach();
            cast.ReplaceWith(value is IdentifierExpression or MemberReferenceExpression or ThisReferenceExpression
                or InvocationExpression or ObjectCreateExpression or IndexerExpression or PrimitiveExpression
                ? value
                : new ParenthesizedExpression(value));
            rewritten++;
        }
        return rewritten;
    }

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
