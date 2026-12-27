using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private Expr BuildFlagCompare(Arm64ConditionalKind c) =>
        Arm64Condition(_flagKind, _flagLeft, _flagRight, c);

    /// <summary>
    /// Carry the flag producer across a block edge. A conditional
    /// branch does not change NZCV, so a successor may reuse the
    /// compare/test/result its predecessors computed — but only when
    /// every predecessor was already emitted, all of them agree on
    /// the producer kind and operands, and the operands are stable
    /// reads (locals, arguments, constants, fields, and pure
    /// combinations of them) whose re-emission at the use site reads
    /// the same value. A disagreeing join, an unemitted predecessor,
    /// or a native/marker/call operand declines to unknown flags,
    /// which stay visible residue rather than a guessed condition.
    /// </summary>
    private void RestoreEntryFlags(Arm64Block block)
    {
        var preds = block.Predecessors;
        if (preds.Count == 0 || !preds.All(_exitFlags.ContainsKey)) return;
        var first = _exitFlags[preds[0]];
        if (first.Kind == FlagKind.Unknown || first.Left is null) return;
        if (!IsStableFlagOperand(first.Left)
            || first.Right is not null && !IsStableFlagOperand(first.Right))
            return;
        foreach (var pred in preds.Skip(1))
        {
            var other = _exitFlags[pred];
            if (other.Kind != first.Kind
                || !SameFlagOperand(first.Left, other.Left)
                || !SameFlagOperand(first.Right, other.Right))
                return;
        }
        _flagKind = first.Kind;
        _flagLeft = first.Left;
        _flagRight = first.Right;
        Counter($"arm64-flag-carry:{first.Kind}:preds{Math.Min(preds.Count, 8)}");
    }

    private static bool IsStableFlagOperand(Expr expr) => expr switch
    {
        ConstExpr or FloatExpr or StringExpr or LocalExpr or ArgExpr
            or StaticFieldExpr => true,
        FieldExpr field => IsStableFlagOperand(field.Instance),
        BinaryExpr binary => IsStableFlagOperand(binary.Left) && IsStableFlagOperand(binary.Right),
        CompareExpr compare => IsStableFlagOperand(compare.Left) && IsStableFlagOperand(compare.Right),
        UnaryExpr unary => IsStableFlagOperand(unary.Operand),
        ConvExpr conv => IsStableFlagOperand(conv.Operand),
        _ => false,
    };

    private static bool SameFlagOperand(Expr? a, Expr? b) =>
        a is null || b is null ? a is null && b is null
        : ReferenceEquals(a, b) || SameValue(a, b) || (a, b) switch
        {
            (BinaryExpr x, BinaryExpr y) => x.Op.Code == y.Op.Code && x.Kind == y.Kind
                && SameFlagOperand(x.Left, y.Left) && SameFlagOperand(x.Right, y.Right),
            (CompareExpr x, CompareExpr y) => x.Condition == y.Condition
                && SameFlagOperand(x.Left, y.Left) && SameFlagOperand(x.Right, y.Right),
            (UnaryExpr x, UnaryExpr y) => x.Op.Code == y.Op.Code
                && SameFlagOperand(x.Operand, y.Operand),
            (ConvExpr x, ConvExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type)
                && SameFlagOperand(x.Operand, y.Operand),
            _ => false,
        };

    /// <summary>
    /// The exact condition a flag source determines, or visible residue for a condition it does not
    /// determine (overflow/carry after an arithmetic result, sign/overflow after a compare, any
    /// condition on unknown flags). Never an unconditional branch, a constant, or a substituted
    /// comparison: those fabricate control flow the native code does not have.
    /// </summary>
    internal static Expr Arm64Condition(FlagKind kind, Expr? left, Expr? right, Arm64ConditionalKind c)
    {
        if (c == Arm64ConditionalKind.AL) return new ConstExpr(1, ValueKind.I4);
        if (kind == FlagKind.Unknown || left is null)
            return new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
        var r = right ?? ZeroLike(left);
        Expr Residue() => new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
        switch (kind)
        {
            case FlagKind.Test:
            case FlagKind.ResultLogical:
            {
                // Logical flag-setting clears carry and overflow, so every condition is exact
                // over the tested/result value.
                Expr tested = left;
                if (kind == FlagKind.Test && !(right is ConstExpr { Value: -1 } || SameValue(left, r)))
                    tested = new BinaryExpr(CilOpCodes.And, left, r, left.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                var zero = ZeroLike(tested);
                return c switch
                {
                    Arm64ConditionalKind.EQ => new CompareExpr(Condition.Eq, tested, zero),
                    Arm64ConditionalKind.NE => new CompareExpr(Condition.Ne, tested, zero),
                    Arm64ConditionalKind.MI or Arm64ConditionalKind.LT => new CompareExpr(Condition.Lt, tested, zero),
                    Arm64ConditionalKind.PL or Arm64ConditionalKind.GE => new CompareExpr(Condition.Ge, tested, zero),
                    Arm64ConditionalKind.GT => new CompareExpr(Condition.Gt, tested, zero),
                    Arm64ConditionalKind.LE => new CompareExpr(Condition.Le, tested, zero),
                    Arm64ConditionalKind.VS or Arm64ConditionalKind.HS or Arm64ConditionalKind.HI => new ConstExpr(0, ValueKind.I4),
                    Arm64ConditionalKind.VC or Arm64ConditionalKind.LO or Arm64ConditionalKind.LS => new ConstExpr(1, ValueKind.I4),
                    _ => Residue(),
                };
            }
            case FlagKind.ResultSignZero:
            {
                // Arithmetic result: N and Z are exact; carry and overflow are not modeled.
                var zero = ZeroLike(left);
                return c switch
                {
                    Arm64ConditionalKind.EQ => new CompareExpr(Condition.Eq, left, zero),
                    Arm64ConditionalKind.NE => new CompareExpr(Condition.Ne, left, zero),
                    Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, left, zero),
                    Arm64ConditionalKind.PL => new CompareExpr(Condition.Ge, left, zero),
                    _ => Residue(),
                };
            }
            case FlagKind.FloatCompare:
                // fcmp sets NZCV to 0110 (equal), 1000 (less), 0010 (greater) or 0011
                // (unordered); each condition below is the exact truth set over those outcomes.
                return c switch
                {
                    Arm64ConditionalKind.EQ => new CompareExpr(Condition.Eq, left, r),
                    Arm64ConditionalKind.NE => new CompareExpr(Condition.Ne, left, r),
                    Arm64ConditionalKind.GT => new CompareExpr(Condition.Gt, left, r),
                    Arm64ConditionalKind.HI => new CompareExpr(Condition.GtUn, left, r),
                    Arm64ConditionalKind.GE => new CompareExpr(Condition.Ge, left, r),
                    Arm64ConditionalKind.HS or Arm64ConditionalKind.PL => new CompareExpr(Condition.GeOrUnordered, left, r),
                    Arm64ConditionalKind.LT => new CompareExpr(Condition.LtUn, left, r),
                    Arm64ConditionalKind.LO or Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, left, r),
                    Arm64ConditionalKind.LE => new CompareExpr(Condition.LeOrUnordered, left, r),
                    Arm64ConditionalKind.LS => new CompareExpr(Condition.Le, left, r),
                    Arm64ConditionalKind.VS => new CompareExpr(Condition.Unordered, left, r),
                    Arm64ConditionalKind.VC => new CompareExpr(Condition.Ordered, left, r),
                    _ => Residue(),
                };
            default: // Compare: signed/unsigned order is exact; N (mi/pl) and V (vs/vc) are not the order.
                // A value compared with itself subtracts to zero with
                // no overflow, and two constants determine every flag
                // exactly at their operand width.
                if (c is Arm64ConditionalKind.MI or Arm64ConditionalKind.PL
                        or Arm64ConditionalKind.VS or Arm64ConditionalKind.VC)
                {
                    if (SameValue(left, r))
                        return new ConstExpr(c is Arm64ConditionalKind.PL or Arm64ConditionalKind.VC ? 1 : 0,
                            ValueKind.I4);
                    if (left is ConstExpr lc && r is ConstExpr rc)
                    {
                        var width = lc.Kind == ValueKind.I8 || rc.Kind == ValueKind.I8 ? 64 : 32;
                        var diff = width == 64
                            ? unchecked(lc.Value - rc.Value)
                            : unchecked((int)lc.Value - (int)rc.Value);
                        var overflow = width == 64
                            ? (lc.Value ^ rc.Value) < 0 && (lc.Value ^ diff) < 0
                            : ((int)lc.Value ^ (int)rc.Value) < 0 && ((int)lc.Value ^ (int)diff) < 0;
                        var set = c switch
                        {
                            Arm64ConditionalKind.MI => diff < 0,
                            Arm64ConditionalKind.PL => diff >= 0,
                            Arm64ConditionalKind.VS => overflow,
                            _ => !overflow,
                        };
                        return new ConstExpr(set ? 1 : 0, ValueKind.I4);
                    }
                }
                // Subtracting zero cannot overflow, so against a zero
                // right operand N is exactly the left sign and V is
                // exactly clear; against anything else they stay residue.
                if (r is ConstExpr { Value: 0 }
                    && c is Arm64ConditionalKind.MI or Arm64ConditionalKind.PL
                        or Arm64ConditionalKind.VS or Arm64ConditionalKind.VC)
                {
                    var zero = ZeroLike(left);
                    return c switch
                    {
                        Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, left, zero),
                        Arm64ConditionalKind.PL => new CompareExpr(Condition.Ge, left, zero),
                        Arm64ConditionalKind.VS => new ConstExpr(0, ValueKind.I4),
                        _ => new ConstExpr(1, ValueKind.I4),
                    };
                }
                return c switch
                {
                    Arm64ConditionalKind.EQ => SimplifyCompare(Condition.Eq, left, r),
                    Arm64ConditionalKind.NE => SimplifyCompare(Condition.Ne, left, r),
                    Arm64ConditionalKind.LT => new CompareExpr(Condition.Lt, left, r),
                    Arm64ConditionalKind.LE => new CompareExpr(Condition.Le, left, r),
                    Arm64ConditionalKind.GT => new CompareExpr(Condition.Gt, left, r),
                    Arm64ConditionalKind.GE => new CompareExpr(Condition.Ge, left, r),
                    Arm64ConditionalKind.LO => new CompareExpr(Condition.LtUn, left, r),
                    Arm64ConditionalKind.LS => new CompareExpr(Condition.LeUn, left, r),
                    Arm64ConditionalKind.HI => new CompareExpr(Condition.GtUn, left, r),
                    Arm64ConditionalKind.HS => new CompareExpr(Condition.GeUn, left, r),
                    _ => Residue(),
                };
        }
    }

    private void SetFlagCompare(Expr left, Expr right)
    {
        _flagKind = FlagKind.Compare;
        _flagLeft = left;
        _flagRight = right;
    }

    private void SetFlagResult(Expr res, bool logical)
    {
        _flagKind = logical ? FlagKind.ResultLogical : FlagKind.ResultSignZero;
        _flagLeft = res;
        _flagRight = ZeroLike(res);
    }

    private void SetFlagUnknown()
    {
        _flagKind = FlagKind.Unknown;
        _flagLeft = _flagRight = null;
    }

    private static CompareExpr SimplifyCompare(Condition cond, Expr left, Expr right)
    {
        if (cond is Condition.Eq or Condition.Ne && right is ConstExpr { Value: 0 })
        {
            if (left is BinaryExpr { Op.Code: CilCode.Sub, Left: var x, Right: ConstExpr c })
                return new CompareExpr(cond, x, c);
            if (left is BinaryExpr { Op.Code: CilCode.Add, Left: var x2, Right: ConstExpr c2 })
                return new CompareExpr(cond, x2, new ConstExpr(-c2.Value, c2.Kind));
        }
        return new CompareExpr(cond, left, right);
    }

    private static bool IsBool01(Expr e) =>
        e.Type?.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
        || e is CompareExpr
        || (e is BinaryExpr { Op.Code: CilCode.And } band && (band.Right is ConstExpr { Value: 1 } || band.Left is ConstExpr { Value: 1 }))
        || (e is BinaryExpr { Op.Code: CilCode.And or CilCode.Or or CilCode.Xor } bb && IsBool01(bb.Left) && IsBool01(bb.Right))
        || (e is ConvExpr c && IsBool01(c.Operand));

    private static Expr FoldBoolBitNot(Expr e, out bool isExactBool)
    {
        if (IsBool01(e)) { isExactBool = true; return e; }
        if (e is UnaryExpr { Op.Code: CilCode.Not, Operand: var inner })
        {
            var innerFolded = FoldBoolBitNot(inner, out var ib);
            if (ib)
            {
                isExactBool = true;
                return new CompareExpr(Condition.Eq, innerFolded, new ConstExpr(0, ValueKind.I4));
            }
        }
        if (e is BinaryExpr { Op.Code: CilCode.And or CilCode.Or or CilCode.Xor } b)
        {
            var fl = FoldBoolBitNot(b.Left, out var lb);
            var fr = FoldBoolBitNot(b.Right, out var rb);
            if (lb && rb)
            {
                isExactBool = true;
                return new BinaryExpr(b.Op, fl, fr, ValueKind.I4);
            }
        }
        isExactBool = false;
        return e;
    }

    private static Expr BitTestCompare(Expr val, int bit, bool zero)
    {
        if (bit == 0)
        {
            var folded = FoldBoolBitNot(val, out var isExactBool);
            if (isExactBool)
                return new CompareExpr(zero ? Condition.Eq : Condition.Ne, folded, new ConstExpr(0, ValueKind.I4));
        }
        var k = val.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
        var masked = new BinaryExpr(CilOpCodes.And, val, new ConstExpr(1L << bit, k), k);
        return new CompareExpr(zero ? Condition.Eq : Condition.Ne, masked, new ConstExpr(0, k));
    }

}
