using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Renders <c>default(T)</c> as the literal it denotes when <c>T</c> is a primitive, <c>string</c> or <c>object</c>.
///
/// Lifted bodies materialize a zero value for every slot the native code does not write, and the prelude of a
/// reconstructed coroutine does the same for each state-machine field, so <c>int i = default(int);</c> is far and away
/// the most common form. No source ever spelled it that way: the value is a zero, and a zero is <c>0</c> — which is
/// also what ILSpy prints for the same slot. Structs, enums, nullable and type parameters keep <c>default(T)</c>,
/// because no literal denotes them and <c>default</c> is the readable form there.
/// </summary>
public static class DefaultValueLiterals
{
    /// <summary>Rewrites every <c>default(T)</c> under <paramref name="root"/> — the node about to be printed.</summary>
    public static void Apply(AstNode root)
    {
        foreach (var node in AstWalk.Collect<DefaultValueExpression>(root).ToList())
            if (Literal(node) is { } literal) node.ReplaceWith(literal);
    }

    /// <summary>
    /// The literal a <c>default</c> of the node's type denotes, or null when it has none. A type parameter and
    /// an unqualified struct are indistinguishable by name, so only the language's own value types are rewritten.
    /// ILSpy models those as a <see cref="PrimitiveType"/>; the coroutine reconstruction synthesizes them as a
    /// <see cref="SimpleType"/> holding the keyword, so both spellings are matched.
    /// </summary>
    private static Expression? Literal(DefaultValueExpression node)
    {
        // `default` is the only spelling in a type position, where a literal would not be one, and `null` is not a
        // value a member can be read through: `default(object).ToString()` is legal C#, `null.ToString()` is CS0023.
        if (node.Parent is CaseLabel or IsExpression or AsExpression or TypeOfExpression) return null;
        if (node.Parent is MemberReferenceExpression { Target: var target } && target == node) return null;
        if (node.Parent is IndexerExpression { Target: var indexed } && indexed == node) return null;
        if (node.Parent is InvocationExpression { Target: var invoked } && invoked == node) return null;
        var type = node.Type;
        var literal = type switch
        {
            PrimitiveType primitive => Literal(primitive.KnownTypeCode),
            SimpleType { TypeArguments.Count: 0 } simple => Literal(simple.Identifier),
            _ => null,
        };
        // `null` is the only literal whose type is not fixed by the literal: `SetText(default(string))` binds one
        // overload and `SetText(null)` is ambiguous (CS0121), and a pattern has no value to match it against (CS8117).
        // Every other literal is a value of exactly one type, so it is safe wherever `default(T)` was.
        return literal is NullReferenceExpression && !HasFixedType(node.Parent) ? null : literal;
    }

    /// <summary>True when the surrounding syntax already forces the type, so a <c>null</c> cannot re-bind.</summary>
    private static bool HasFixedType(AstNode? parent) => parent switch
    {
        VariableInitializer => true, // T x = null;  and { null, ... }
        AssignmentExpression => true,
        ReturnStatement => true,
        ConditionalExpression => true, // both arms are converted to the other arm's type
        // x == null, but not `default(object) is IDisposable d`: the same node kind carries the type test.
        BinaryOperatorExpression binary => binary.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality,
        ParenthesizedExpression => true,
        CastExpression => true,
        ArrayInitializerExpression => true,
        ThrowStatement => true,
        _ => false,
    };

    private static Expression? Literal(KnownTypeCode code) => code switch
    {
        KnownTypeCode.Boolean => new PrimitiveExpression(false),
        KnownTypeCode.Char => new PrimitiveExpression('\0'),
        KnownTypeCode.SByte or KnownTypeCode.Byte or KnownTypeCode.Int16 or KnownTypeCode.UInt16
            or KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Int64 or KnownTypeCode.UInt64 =>
            new PrimitiveExpression(0),
        KnownTypeCode.Single => new PrimitiveExpression(0f),
        KnownTypeCode.Double => new PrimitiveExpression(0d),
        KnownTypeCode.Decimal => new PrimitiveExpression(0m),
        KnownTypeCode.String or KnownTypeCode.Object => new NullReferenceExpression(),
        _ => null,
    };

    private static Expression? Literal(string identifier) => identifier switch
    {
        "bool" => new PrimitiveExpression(false),
        "char" => new PrimitiveExpression('\0'),
        "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" => new PrimitiveExpression(0),
        "float" => new PrimitiveExpression(0f),
        "double" => new PrimitiveExpression(0d),
        "decimal" => new PrimitiveExpression(0m),
        "string" or "object" => new NullReferenceExpression(),
        _ => null,
    };
}
