using System.Globalization;
using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Folds comparisons whose operands are both literals (<c>1 == 0</c>, <c>null != null</c>) and conditionals over
/// them. Both operands are literals, so no side effect can be lost, and the C# compiler would never have emitted
/// such a comparison - they come from the lifter.
/// <para>
/// A literal condition is <b>not</b> trusted as control flow: the lifter writes <c>1 != 0</c> when it cannot recover
/// the native comparison, so pruning a branch on it would pick a path the program may not take. Conditionals are
/// therefore only reduced to their value arm - the arm the surrounding code actually consumes - never to <c>null</c>.
/// </para>
/// </summary>
public static class LiteralComparisonFolder
{
    public static void Apply(SyntaxTree tree)
    {
        // A fold can expose a parent fold (`(1 == 0) ? a : b`), so repeat until nothing changes.
        for (var round = 0; round < 4; round++)
        {
            var changed = false;
            foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree, static _ => true))
            {
                if (b.Parent is null || !TryFold(b, out var value)) continue;
                b.ReplaceWith(new PrimitiveExpression(value));
                changed = true;
            }
            foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static x => x.Operator == UnaryOperatorType.Not))
            {
                if (u.Parent is null || Constant(u.Expression) is not { } inner) continue;
                u.ReplaceWith(new PrimitiveExpression(!inner));
                changed = true;
            }
            foreach (var c in AstWalk.Collect<ConditionalExpression>(tree, static x => Constant(x.Condition) is not null))
            {
                if (c.Parent is null || Constant(c.Condition) is not { } cond) continue;
                // These conditions are the lifter's `1 != 0` placeholders for a comparison it could not recover, so the
                // literal truth value is not the program's. Keeping the value arm yields the expression the code then
                // uses; keeping a null arm would emit `null.Member()` - never do that. Decide before detaching.
                var arm = cond ? c.TrueExpression : c.FalseExpression;
                if (arm is NullReferenceExpression || arm is PrimitiveExpression { Value: null }) continue;
                var kept = arm.Detach();
                // `((false) ? null : x) != null` - drop the wrapper the conditional needed, not the new operand.
                if (c.Parent is ParenthesizedExpression paren && IsAtomic(kept)) paren.ReplaceWith(kept);
                else c.ReplaceWith(kept);
                changed = true;
            }
            if (!changed) return;
        }
    }

    /// <summary>A primary expression, whose parentheses cannot change how it binds.</summary>
    private static bool IsAtomic(Expression e) => e is IdentifierExpression or PrimitiveExpression or NullReferenceExpression
        or ThisReferenceExpression or MemberReferenceExpression { Target: not null } or InvocationExpression;

    /// <summary>The boolean a condition provably is, looking through the parentheses the matcher may have left.</summary>
    private static bool? Constant(Expression e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e is PrimitiveExpression { Value: bool b } ? b : null;
    }

    private static bool TryFold(BinaryOperatorExpression b, out object value)
    {
        value = false;
        var left = b.Left;
        var right = b.Right;
        var op = b.Operator;

        // null: only identity against null or another literal is decidable.
        if (left is NullReferenceExpression || right is NullReferenceExpression)
        {
            if (op is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality)) return false;
            var other = left is NullReferenceExpression ? right : left;
            var bothNull = other is NullReferenceExpression;
            var otherNonNull = other is PrimitiveExpression { Value: not null };
            if (!bothNull && !otherNonNull) return false;
            var equal = bothNull;
            value = op == BinaryOperatorType.Equality ? equal : !equal;
            return true;
        }

        if (left is not PrimitiveExpression l || right is not PrimitiveExpression r) return false;

        switch (op)
        {
            case BinaryOperatorType.Equality or BinaryOperatorType.InEquality:
                if (l.Value is bool lb && r.Value is bool rb)
                {
                    value = op == BinaryOperatorType.Equality ? lb == rb : lb != rb;
                    return true;
                }
                if (l.Value is string ls && r.Value is string rs)
                {
                    var eq = string.Equals(ls, rs, StringComparison.Ordinal);
                    value = op == BinaryOperatorType.Equality ? eq : !eq;
                    return true;
                }
                if (TryNumber(l, out var ln) && TryNumber(r, out var rn))
                {
                    value = op == BinaryOperatorType.Equality ? ln == rn : ln != rn;
                    return true;
                }
                // Mixed kinds (e.g. an integer literal against a string): the comparison is the lifter's, leave it.
                return false;
            case BinaryOperatorType.LessThan or BinaryOperatorType.GreaterThan
                 or BinaryOperatorType.LessThanOrEqual or BinaryOperatorType.GreaterThanOrEqual:
                if (!TryNumber(l, out var a) || !TryNumber(r, out var c)) return false;
                value = op switch
                {
                    BinaryOperatorType.LessThan => a < c,
                    BinaryOperatorType.GreaterThan => a > c,
                    BinaryOperatorType.LessThanOrEqual => a <= c,
                    _ => a >= c,
                };
                return true;
            case BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr or BinaryOperatorType.ExclusiveOr:
                if (l.Value is not bool lbv || r.Value is not bool rbv) return false;
                value = op switch
                {
                    BinaryOperatorType.BitwiseAnd => lbv & rbv,
                    BinaryOperatorType.BitwiseOr => lbv | rbv,
                    _ => lbv ^ rbv,
                };
                return true;
            default:
                return false;
        }
    }

    private static bool TryNumber(PrimitiveExpression p, out double value)
    {
        switch (p.Value)
        {
            case int or long or short or sbyte or byte or ushort or uint or ulong
                 or float or double or decimal or char:
                value = Convert.ToDouble(p.Value, CultureInfo.InvariantCulture);
                return true;
            default:
                value = 0;
                return false;
        }
    }
}
