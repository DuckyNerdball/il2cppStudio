using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Turns setcc-style integer booleans back into C# booleans: <c>((isPlaying ? 1u : 0u) ^ 1u) != 0</c> → <c>!isPlaying</c>,
/// <c>((a ? 1u : 0u) &amp; (b ? 1u : 0u)) == 0</c> → <c>!(a &amp;&amp; b)</c>. <c>&amp;</c>/<c>|</c> become <c>&amp;&amp;</c>/<c>||</c>
/// only when the right operand has no side effects (otherwise short-circuiting would change behaviour).
/// Float comparisons are never inverted (NaN), only wrapped in <c>!</c>. Parentheses are added later by the printer.
/// </summary>
public static class BoolNormalizer
{
    public static void Apply(SyntaxTree tree)
    {
        BoolLocalPromoter.Apply(tree);
        PropagateKnownEquality(tree);
        for (var pass = 0; pass < 4; pass++)
        {
            var changed = false;
            var bins = new List<BinaryOperatorExpression>();
            var conds = new List<ConditionalExpression>();
            AstWalk.ForEachNode(tree, n =>
            {
                if (n is BinaryOperatorExpression b && b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality)
                    bins.Add(b);
                else if (n is ConditionalExpression c && c.Parent is IfElseStatement or WhileStatement)
                    conds.Add(c);
            });
            foreach (var b in bins)
            {
                if (b.Parent is null) continue;
                var (other, zero) = IsZero(b.Right) ? (b.Left, true) : IsZero(b.Left) ? (b.Right, true) : (null, false);
                if (!zero || other is null || TryBool(other) is not { } value) continue;
                b.ReplaceWith(b.Operator == BinaryOperatorType.InEquality ? value : Not(value));
                changed = true;
            }
            foreach (var c in conds)
            {
                // `x ? true : false` style left over after promotion in boolean positions (if / while conditions).
                if (c.Parent is IfElseStatement or WhileStatement && TryBool(c) is { } v) { c.ReplaceWith(v); changed = true; }
            }
            if (!changed) break;
        }
    }

    /// <summary>The boolean an integer-valued 0/1 expression stands for, or null.</summary>
    public static Expression? TryBool(Expression? e)
    {
        switch (e)
        {
            case ParenthesizedExpression p: return TryBool(p.Expression);
            case CastExpression { Type: PrimitiveType { Keyword: "uint" or "int" or "byte" } } cast: return TryBool(cast.Expression);
            case ConditionalExpression c when IsOne(c.TrueExpression) && IsZero(c.FalseExpression): return c.Condition.Clone();
            case ConditionalExpression c when IsZero(c.FalseExpression) && TryBool(c.TrueExpression) is { } t:
                return new BinaryOperatorExpression(c.Condition.Clone(), BinaryOperatorType.ConditionalAnd, t);
            case BinaryOperatorExpression { Operator: BinaryOperatorType.ExclusiveOr } x when IsOne(x.Right) && TryBool(x.Left) is { } l: return Not(l);
            case BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } maskAnd
                when IsMaskWithLowBitSet(maskAnd.Right) && TryBoolLowBit(maskAnd.Left) is { } bLeft:
                return bLeft;
            case BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } maskAnd
                when IsMaskWithLowBitSet(maskAnd.Left) && TryBoolLowBit(maskAnd.Right) is { } bRight:
                return bRight;
            case BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr } a
                when TryBool(a.Left) is { } l && TryBool(a.Right) is { } r:
                var pure = EmptyIfRemover.IsPure(a.Right);
                var op = a.Operator == BinaryOperatorType.BitwiseAnd
                    ? pure ? BinaryOperatorType.ConditionalAnd : BinaryOperatorType.BitwiseAnd
                    : pure ? BinaryOperatorType.ConditionalOr : BinaryOperatorType.BitwiseOr;
                return new BinaryOperatorExpression(l, op, r);
            default: return null;
        }
    }

    private static Expression? TryBoolLowBit(Expression? e)
    {
        if (TryBool(e) is { } direct) return direct;
        return e switch
        {
            ParenthesizedExpression p => TryBoolLowBit(p.Expression),
            CastExpression { Type: PrimitiveType { Keyword: "uint" or "int" or "byte" } } cast => TryBoolLowBit(cast.Expression),
            UnaryOperatorExpression { Operator: UnaryOperatorType.BitNot } not when TryBoolLowBit(not.Expression) is { } inner => Not(inner),
            BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr } a
                when TryBoolLowBit(a.Left) is { } l && TryBoolLowBit(a.Right) is { } r =>
                new BinaryOperatorExpression(l,
                    a.Operator == BinaryOperatorType.BitwiseAnd
                        ? (EmptyIfRemover.IsPure(a.Right) ? BinaryOperatorType.ConditionalAnd : BinaryOperatorType.BitwiseAnd)
                        : (EmptyIfRemover.IsPure(a.Right) ? BinaryOperatorType.ConditionalOr : BinaryOperatorType.BitwiseOr),
                    r),
            _ => null,
        };
    }

    public static Expression Not(Expression e) => e switch
    {
        UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u => u.Expression.Clone(),
        ParenthesizedExpression p => Not(p.Expression),
        BinaryOperatorExpression { Operator: BinaryOperatorType.Equality, Left: { } eqL, Right: { } eqR } => new BinaryOperatorExpression(eqL.Clone(), BinaryOperatorType.InEquality, eqR.Clone()),
        BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality, Left: { } neL, Right: { } neR } => new BinaryOperatorExpression(neL.Clone(), BinaryOperatorType.Equality, neR.Clone()),
        BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalOr } b when b.Left is not null && b.Right is not null && EmptyIfRemover.IsPure(b.Right) =>
            new BinaryOperatorExpression(Not(b.Left), BinaryOperatorType.ConditionalAnd, Not(b.Right)),
        _ => new UnaryOperatorExpression(UnaryOperatorType.Not, e.Clone()),
    };

    private static void PropagateKnownEquality(SyntaxTree tree)
    {
        var ifsList = AstWalk.Collect<IfElseStatement>(tree, static i =>
            i.Condition is BinaryOperatorExpression { Operator: BinaryOperatorType.Equality, Left: IdentifierExpression, Right: PrimitiveExpression { Value: int } });
        foreach (var ifs in ifsList)
        {
            if (ifs.Condition is not BinaryOperatorExpression { Operator: BinaryOperatorType.Equality, Left: IdentifierExpression id, Right: PrimitiveExpression { Value: int k } })
                continue;
            var name = id.Identifier;
            var modified = false;
            var cmps = new List<BinaryOperatorExpression>();
            AstWalk.ForEachNode(ifs.TrueStatement, n =>
            {
                if (modified) return;
                if (n is AssignmentExpression a && a.Left is IdentifierExpression w && w.Identifier == name
                    || n is DirectionExpression d && d.Expression is IdentifierExpression wd && wd.Identifier == name
                    || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                       && u.Expression is IdentifierExpression wu && wu.Identifier == name)
                    modified = true;
                else if (n is BinaryOperatorExpression b && b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality)
                    cmps.Add(b);
            });
            if (modified) continue;

            foreach (var cmp in cmps)
            {
                if (cmp.Parent is null || !IsZero(cmp.Right)) continue;
                var inner = cmp.Left;
                while (inner is CastExpression or ParenthesizedExpression)
                    inner = inner is CastExpression c ? c.Expression : ((ParenthesizedExpression)inner).Expression;
                if (inner is not IdentifierExpression r || r.Identifier != name) continue;
                var val = cmp.Operator == BinaryOperatorType.InEquality ? k != 0 : k == 0;
                cmp.ReplaceWith(new PrimitiveExpression(val));
            }
        }
    }

    public static bool IsZero(Expression? e) => e is PrimitiveExpression { Value: 0 or 0u or 0L or (byte)0 or false };
    public static bool IsOne(Expression? e) => e is PrimitiveExpression { Value: 1 or 1u or 1L or (byte)1 or true };

    private static bool IsMaskWithLowBitSet(Expression? e) => e switch
    {
        ParenthesizedExpression p => IsMaskWithLowBitSet(p.Expression),
        CastExpression c => IsMaskWithLowBitSet(c.Expression),
        PrimitiveExpression { Value: int i } => (i & 1) == 1 && i > 0,
        PrimitiveExpression { Value: uint u } => (u & 1u) == 1u && u > 0u,
        PrimitiveExpression { Value: long l } => (l & 1L) == 1L && l > 0L,
        PrimitiveExpression { Value: ulong ul } => (ul & 1UL) == 1UL && ul > 0UL,
        PrimitiveExpression { Value: byte b } => (b & 1) == 1,
        _ => false,
    };
}
