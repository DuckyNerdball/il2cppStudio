using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Clean-room Hacker's Delight (Ch. 10) exact constant-division and paired-remainder folder.
/// Every candidate strength-reduced sequence is mathematically verified (over <see cref="Int128"/> /
/// <see cref="UInt128"/> plus boundary test vectors) before folding. Any mismatch declines untouched.
/// </summary>
internal static class ConstantDivisions
{
    private static readonly int[] BoundaryS32 =
        [0, 1, 2, 3, -1, -2, -3, 0x7FFF, -0x8000, 0x10000, -0x10000, 0x1000000, -0x1000000, int.MaxValue - 1, int.MaxValue, int.MinValue + 1, int.MinValue];

    private static readonly uint[] BoundaryU32 =
        [0u, 1u, 2u, 3u, 0x7FFFu, 0x10000u, 0x7FFFFFFFu, 0x80000000u, 0x80000001u, uint.MaxValue - 1u, uint.MaxValue];

    private static readonly long[] BoundaryS64 =
        [0L, 1L, 2L, -1L, -2L, 0x7FFFFFFFL, -0x80000000L, 1L << 40, -(1L << 40), long.MaxValue - 1L, long.MaxValue, long.MinValue + 1L, long.MinValue];

    private static readonly ulong[] BoundaryU64 =
        [0UL, 1UL, 2UL, 0xFFFFFFFFUL, 1UL << 40, (ulong)long.MaxValue, 0x8000000000000000UL, ulong.MaxValue - 1UL, ulong.MaxValue];

    /// <summary>
    /// Attempts to fold a strength-reduced integer division or paired remainder expression back into
    /// exact CIL <c>div</c>/<c>div.un</c>/<c>rem</c>/<c>rem.un</c>. Returns <c>null</c> on decline.
    /// </summary>
    internal static Expr? TryFold(Expr expr, CorLibTypeFactory f)
    {
        _ = f;
        if (expr is not BinaryExpr b) return null;
        return b.Op.Code switch
        {
            CilCode.Sub => TryFoldPairedRemainder(b),
            CilCode.Add => TryFoldSignedMagicFinalize(b),
            CilCode.Shr or CilCode.Shr_Un => TryFoldShiftDiv(b),
            _ => null,
        };
    }

    // ------------------------------------------------------------ paired remainder: x - (x / d) * d

    private static Expr? TryFoldPairedRemainder(BinaryExpr sub)
    {
        // First check signed magic finalize form `q - (x >> 31)` / `q - (x >> 63)`!
        if (TryFoldSignedMagicFinalize(sub) is { } magicDiv)
            return magicDiv;

        // Remainder pattern: `x - (q * d)` where `q` is `Div(x', d')` or `Div_Un(x', d')`.
        if (sub.Kind is not (ValueKind.I4 or ValueKind.I8)) return null;
        if (!TryMatchScaledByConst(sub.Right, out var scaledBase, out var factor)) return null;
        scaledBase = UnwrapSameWidthConv(scaledBase, sub.Kind);
        if (scaledBase is not BinaryExpr { Op.Code: CilCode.Div or CilCode.Div_Un, Right: ConstExpr divConst } div)
            return null;

        var isSigned = div.Op.Code == CilCode.Div;
        var divisor = sub.Kind == ValueKind.I4 ? (long)unchecked((int)divConst.Value) : divConst.Value;
        var mulFactor = sub.Kind == ValueKind.I4 ? (long)unchecked((int)factor) : factor;
        if (divisor != mulFactor || divisor == 0) return null;

        // Reject signed `x % -1` / `x % int.MinValue` edge surprises if divisor is -1 (0 always holds).
        if (isSigned && sub.Kind == ValueKind.I4 && divisor == -1) return null;
        if (isSigned && sub.Kind == ValueKind.I8 && divisor == -1) return null;

        if (!RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(sub.Left, sub.Kind), UnwrapSameWidthConv(div.Left, sub.Kind)))
            return null;

        return new BinaryExpr(
            isSigned ? CilOpCodes.Rem : CilOpCodes.Rem_Un,
            div.Left,
            new ConstExpr(divisor, sub.Kind),
            sub.Kind);
    }

    private static bool TryMatchScaledByConst(Expr expr, out Expr baseExpr, out long factor)
    {
        expr = UnwrapSameWidthConv(expr, expr.Kind);
        switch (expr)
        {
            case BinaryExpr { Op.Code: CilCode.Mul, Left: var l, Right: ConstExpr rc }:
                baseExpr = l; factor = rc.Value; return true;
            case BinaryExpr { Op.Code: CilCode.Mul, Left: ConstExpr lc, Right: var r }:
                baseExpr = r; factor = lc.Value; return true;
            case BinaryExpr { Op.Code: CilCode.Shl, Left: var l, Right: ConstExpr rc } when rc.Value is >= 0 and < 63:
                if (TryMatchScaledByConst(l, out var innerBase, out var innerFactor))
                {
                    baseExpr = innerBase;
                    factor = unchecked(innerFactor << (int)rc.Value);
                    return true;
                }
                baseExpr = l;
                factor = 1L << (int)rc.Value;
                return true;
            case BinaryExpr { Op.Code: CilCode.Add, Left: var l, Right: var r }:
            {
                var lBase = l; long lFactor = 1;
                var rBase = r; long rFactor = 1;
                if (TryMatchScaledByConst(l, out var lb, out var lf)) { lBase = lb; lFactor = lf; }
                if (TryMatchScaledByConst(r, out var rb, out var rf)) { rBase = rb; rFactor = rf; }
                if (RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(lBase, expr.Kind), UnwrapSameWidthConv(rBase, expr.Kind)))
                {
                    baseExpr = lBase;
                    factor = unchecked(lFactor + rFactor);
                    return true;
                }
                break;
            }
            case BinaryExpr { Op.Code: CilCode.Sub, Left: var l, Right: var r }:
            {
                var lBase = l; long lFactor = 1;
                var rBase = r; long rFactor = 1;
                if (TryMatchScaledByConst(l, out var lb, out var lf)) { lBase = lb; lFactor = lf; }
                if (TryMatchScaledByConst(r, out var rb, out var rf)) { rBase = rb; rFactor = rf; }
                if (RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(lBase, expr.Kind), UnwrapSameWidthConv(rBase, expr.Kind)))
                {
                    baseExpr = lBase;
                    factor = unchecked(lFactor - rFactor);
                    return true;
                }
                break;
            }
        }
        baseExpr = null!;
        factor = 0;
        return false;
    }

    // ------------------------------------------------------------ signed magic finalization

    private static Expr? TryFoldSignedMagicFinalize(BinaryExpr expr)
    {
        var kind = expr.Kind;
        if (kind is not (ValueKind.I4 or ValueKind.I8)) return null;
        var bitWidth = kind == ValueKind.I4 ? 32 : 64;
        var signShift = bitWidth - 1;

        // Form 1: `q + (q >>> (W-1))`
        if (expr.Op.Code == CilCode.Add && TryMatchSignAdd(expr.Left, expr.Right, signShift, out var qNode))
            return ResolveSignedMagicCore(qNode, kind, addSignBit: true);
        if (expr.Op.Code == CilCode.Add && TryMatchSignAdd(expr.Right, expr.Left, signShift, out qNode))
            return ResolveSignedMagicCore(qNode, kind, addSignBit: true);

        // Form 2: `q - (x >> (W-1))` or `q + (x >>> (W-1))`
        if (expr.Op.Code == CilCode.Sub
            && expr.Right is BinaryExpr { Op.Code: CilCode.Shr, Right: ConstExpr sc1 } sr1
            && sc1.Value == signShift)
        {
            var xFromSign = UnwrapSameWidthConv(sr1.Left, kind);
            return ResolveSignedMagicCore(expr.Left, kind, addSignBit: true, expectedX: xFromSign);
        }
        if (expr.Op.Code == CilCode.Add)
        {
            if (expr.Right is BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr sc2 } sr2 && sc2.Value == signShift)
            {
                var xFromSign = UnwrapSameWidthConv(sr2.Left, kind);
                return ResolveSignedMagicCore(expr.Left, kind, addSignBit: true, expectedX: xFromSign);
            }
            if (expr.Left is BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr sc3 } sr3 && sc3.Value == signShift)
            {
                var xFromSign = UnwrapSameWidthConv(sr3.Left, kind);
                return ResolveSignedMagicCore(expr.Right, kind, addSignBit: true, expectedX: xFromSign);
            }
        }
        return null;
    }

    private static bool TryMatchSignAdd(Expr qCandidate, Expr signCandidate, int signShift, out Expr q)
    {
        q = qCandidate;
        if (signCandidate is BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr sc } sr
            && sc.Value == signShift
            && RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(qCandidate, qCandidate.Kind), UnwrapSameWidthConv(sr.Left, sr.Left.Kind)))
            return true;
        return false;
    }

    private static Expr? ResolveSignedMagicCore(Expr qNode, ValueKind kind, bool addSignBit, Expr? expectedX = null)
    {
        qNode = UnwrapSameWidthConv(qNode, kind);
        var shift = 0;
        var hiNode = qNode;
        if (qNode is BinaryExpr { Op.Code: CilCode.Shr, Right: ConstExpr sc } shr)
        {
            if (sc.Value is < 0 or >= 64) return null;
            shift = (int)sc.Value;
            hiNode = UnwrapSameWidthConv(shr.Left, kind);
        }

        // Optional `+ x` / `- x` correction around mulhi.
        var addSubSign = 0;
        Expr? xFromCorr = null;
        if (hiNode is BinaryExpr { Op.Code: CilCode.Add or CilCode.Sub } corr)
        {
            if (TryMatchSignedMulHi(corr.Left, kind, out var xL, out var mL))
            {
                xFromCorr = UnwrapSameWidthConv(corr.Right, kind);
                if (!RegisterTracker.AreStructurallyEqual(xL, xFromCorr)) return null;
                addSubSign = corr.Op.Code == CilCode.Add ? 1 : -1;
                if (expectedX is not null && !RegisterTracker.AreStructurallyEqual(expectedX, xL)) return null;
                return FindAndVerifySignedDivisor(xL, mL, shift, addSubSign, addSignBit, kind);
            }
            if (corr.Op.Code == CilCode.Add && TryMatchSignedMulHi(corr.Right, kind, out var xR, out var mR))
            {
                xFromCorr = UnwrapSameWidthConv(corr.Left, kind);
                if (!RegisterTracker.AreStructurallyEqual(xR, xFromCorr)) return null;
                addSubSign = 1;
                if (expectedX is not null && !RegisterTracker.AreStructurallyEqual(expectedX, xR)) return null;
                return FindAndVerifySignedDivisor(xR, mR, shift, addSubSign, addSignBit, kind);
            }
        }

        if (TryMatchSignedMulHi(hiNode, kind, out var x, out var magic))
        {
            if (expectedX is not null && !RegisterTracker.AreStructurallyEqual(expectedX, x)) return null;
            return FindAndVerifySignedDivisor(x, magic, shift, addSubSign: 0, addSignBit, kind);
        }

        return null;
    }

    // ------------------------------------------------------------ shift-based divisions

    private static Expr? TryFoldShiftDiv(BinaryExpr shr)
    {
        var kind = shr.Kind;
        if (kind is not (ValueKind.I4 or ValueKind.I8)) return null;
        if (shr.Right is not ConstExpr sc || sc.Value is < 0 or >= 64) return null;
        var shift = (int)sc.Value;

        if (shr.Op.Code == CilCode.Shr)
        {
            // Signed power-of-2 division:
            //   (x + ((x >> (W-1)) >>> (W-k))) >> k
            //   (x + ((x >> (W-1)) & ((1 << k) - 1))) >> k
            if (TryFoldSignedPow2(shr.Left, shift, kind) is { } pow2Div)
                return pow2Div;
            return null;
        }

        // Unsigned 32/64-bit magic division:
        //   Form A (direct): mulhi_u(x, M) >>> s
        var inner = UnwrapSameWidthConv(shr.Left, kind);
        if (TryMatchUnsignedMulHi(inner, kind, out var xDirect, out var mDirect))
            return FindAndVerifyUnsignedDivisor(xDirect, mDirect, shift, addOverflow: false, kind);

        //   Form B (overflow-add): (((x - hi) >>> 1) + hi) >>> (s - 1)
        if (inner is BinaryExpr { Op.Code: CilCode.Add } ovAdd
            && TryMatchUnsignedOverflowAdd(ovAdd, kind, out var xOv, out var mOv))
        {
            return FindAndVerifyUnsignedDivisor(xOv, mOv, shift + 1, addOverflow: true, kind);
        }

        return null;
    }

    private static bool TryMatchUnsignedOverflowAdd(BinaryExpr add, ValueKind kind, out Expr x, out ulong magic)
    {
        x = null!;
        magic = 0;
        // Try both operand orders: `((x - hi) >>> 1) + hi` and `hi + ((x - hi) >>> 1)`.
        if (MatchOverflowAddOrdered(add.Left, add.Right, kind, out x, out magic)) return true;
        if (MatchOverflowAddOrdered(add.Right, add.Left, kind, out x, out magic)) return true;
        return false;
    }

    private static bool MatchOverflowAddOrdered(Expr halfDiffNode, Expr hiNode, ValueKind kind, out Expr x, out ulong magic)
    {
        x = null!;
        magic = 0;
        hiNode = UnwrapSameWidthConv(hiNode, kind);
        if (!TryMatchUnsignedMulHi(hiNode, kind, out var hiX, out var hiM)) return false;
        halfDiffNode = UnwrapSameWidthConv(halfDiffNode, kind);
        if (halfDiffNode is not BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr { Value: 1 } } half)
            return false;
        if (UnwrapSameWidthConv(half.Left, kind) is not BinaryExpr { Op.Code: CilCode.Sub } diff)
            return false;
        var diffX = UnwrapSameWidthConv(diff.Left, kind);
        var diffHi = UnwrapSameWidthConv(diff.Right, kind);
        if (!RegisterTracker.AreStructurallyEqual(diffX, hiX)) return false;
        if (!RegisterTracker.AreStructurallyEqual(diffHi, hiNode)) return false;
        x = hiX;
        magic = hiM;
        return true;
    }

    private static Expr? TryFoldSignedPow2(Expr expr, int k, ValueKind kind)
    {
        var width = kind == ValueKind.I4 ? 32 : 64;
        if (k < 1 || k > width - 2) return null;
        var inner = UnwrapSameWidthConv(expr, kind);
        if (inner is not BinaryExpr { Op.Code: CilCode.Add } add) return null;

        bool MatchBias(Expr xCand, Expr biasCand)
        {
            var xNorm = UnwrapSameWidthConv(xCand, kind);
            var bNorm = UnwrapSameWidthConv(biasCand, kind);
            // Bias form 1: (x >> (W-1)) >>> (W-k)
            if (bNorm is BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr rs } s1
                && rs.Value == width - k
                && UnwrapSameWidthConv(s1.Left, kind) is BinaryExpr { Op.Code: CilCode.Shr, Right: ConstExpr ss } sign1
                && ss.Value == width - 1
                && RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(sign1.Left, kind), xNorm))
                return true;
            // Bias form 2: (x >> (W-1)) & ((1 << k) - 1)
            var wantMask = (1UL << k) - 1UL;
            if (bNorm is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr mc } a2
                && (kind == ValueKind.I4 ? (uint)mc.Value : (ulong)mc.Value) == wantMask
                && UnwrapSameWidthConv(a2.Left, kind) is BinaryExpr { Op.Code: CilCode.Shr, Right: ConstExpr ss2 } sign2
                && ss2.Value == width - 1
                && RegisterTracker.AreStructurallyEqual(UnwrapSameWidthConv(sign2.Left, kind), xNorm))
                return true;
            return false;
        }

        if (MatchBias(add.Left, add.Right))
            return new BinaryExpr(CilOpCodes.Div, add.Left, new ConstExpr(1L << k, kind), kind);
        if (MatchBias(add.Right, add.Left))
            return new BinaryExpr(CilOpCodes.Div, add.Right, new ConstExpr(1L << k, kind), kind);
        return null;
    }

    // ------------------------------------------------------------ mulhi extractors

    private static bool TryMatchSignedMulHi(Expr expr, ValueKind kind, out Expr x, out long magic)
    {
        x = null!;
        magic = 0;
        if (kind == ValueKind.I8)
        {
            if (expr is not MulHiExpr { Signed: true } mh) return false;
            if (mh.Right is ConstExpr rc) { x = mh.Left; magic = rc.Value; return true; }
            if (mh.Left is ConstExpr lc) { x = mh.Right; magic = lc.Value; return true; }
            return false;
        }

        // 32-bit signed mulhi emitted by InstructionTranslators:
        //   ConvExpr(Shr(Mul(ConvExpr(x, Int64), ConvExpr(M, Int64)), 32), Int32)
        if (expr is ConvExpr cv && cv.Type?.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4)
            expr = cv.Operand;
        if (expr is not BinaryExpr { Op.Code: CilCode.Shr or CilCode.Shr_Un, Right: ConstExpr { Value: 32 }, Left: var prod })
            return false;
        if (prod is not BinaryExpr { Op.Code: CilCode.Mul } mul) return false;
        var l = UnwrapWideningConv(mul.Left, allowUnsigned: false);
        var r = UnwrapWideningConv(mul.Right, allowUnsigned: false);
        if (r is ConstExpr rc32) { x = l; magic = unchecked((int)rc32.Value); return true; }
        if (l is ConstExpr lc32) { x = r; magic = unchecked((int)lc32.Value); return true; }
        return false;
    }

    private static bool TryMatchUnsignedMulHi(Expr expr, ValueKind kind, out Expr x, out ulong magic)
    {
        x = null!;
        magic = 0;
        if (kind == ValueKind.I8)
        {
            if (expr is not MulHiExpr { Signed: false } mh) return false;
            if (mh.Right is ConstExpr rc) { x = mh.Left; magic = unchecked((ulong)rc.Value); return true; }
            if (mh.Left is ConstExpr lc) { x = mh.Right; magic = unchecked((ulong)lc.Value); return true; }
            return false;
        }

        if (expr is ConvExpr cv && cv.Type?.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4)
            expr = cv.Operand;
        if (expr is not BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr { Value: 32 }, Left: var prod })
            return false;
        if (prod is not BinaryExpr { Op.Code: CilCode.Mul } mul) return false;
        // Require unsigned widening (UInt64) so signed `imul` is never misread as unsigned `mul`!
        if (!IsUnsignedWideningOrConst(mul.Left) || !IsUnsignedWideningOrConst(mul.Right))
            return false;
        var l = UnwrapWideningConv(mul.Left, allowUnsigned: true);
        var r = UnwrapWideningConv(mul.Right, allowUnsigned: true);
        if (r is ConstExpr rc32) { x = l; magic = unchecked((uint)rc32.Value); return true; }
        if (l is ConstExpr lc32) { x = r; magic = unchecked((uint)lc32.Value); return true; }
        return false;
    }

    private static bool IsUnsignedWideningOrConst(Expr e) =>
        e is ConstExpr
        || (e is ConvExpr cv && cv.Type?.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8);

    private static Expr UnwrapWideningConv(Expr e, bool allowUnsigned)
    {
        while (e is ConvExpr cv && cv.Type?.ElementType is var et
            && (allowUnsigned ? et == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8
                              : et == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8))
            e = cv.Operand;
        return e;
    }

    private static Expr UnwrapSameWidthConv(Expr e, ValueKind kind)
    {
        while (e is ConvExpr cv && cv.Kind == kind && cv.Operand.Kind == kind)
            e = cv.Operand;
        return e;
    }

    // ------------------------------------------------------------ exact Hacker's Delight verification

    private static Expr? FindAndVerifySignedDivisor(Expr x, long magic, int shift, int addSubSign, bool addSignBit, ValueKind kind)
    {
        if (kind == ValueKind.I4)
        {
            var m32 = unchecked((int)magic);
            var effMagic = addSubSign switch
            {
                1 => (long)m32 + (1L << 32),
                -1 => (long)m32 - (1L << 32),
                _ => (long)m32,
            };
            if (effMagic == 0) return null;
            var numer = (Int128)1 << (32 + shift);
            var absM = effMagic < 0 ? -(Int128)effMagic : (Int128)effMagic;
            if (absM == 0) return null;
            var absD = (absM == 0) ? 0 : (long)((numer + absM - 1) / absM);
            if (absD is < 2 or > int.MaxValue) return null;
            var d = effMagic < 0 ? -(int)absD : (int)absD;
            if (!VerifySigned32(d, m32, shift, addSubSign, addSignBit)) return null;
            return new BinaryExpr(CilOpCodes.Div, x, new ConstExpr(d, ValueKind.I4), ValueKind.I4);
        }

        // 64-bit signed
        var effM64 = addSubSign switch
        {
            1 => (Int128)magic + ((Int128)1 << 64),
            -1 => (Int128)magic - ((Int128)1 << 64),
            _ => (Int128)magic,
        };
        if (effM64 == 0) return null;
        var numer64 = (Int128)1 << (64 + shift);
        var absM64 = effM64 < 0 ? -effM64 : effM64;
        // Guard against shift == 63 overflow in Int128: use UInt128 when shift >= 62.
        if (shift >= 62) return null;
        var absD64 = (numer64 + absM64 - 1) / absM64;
        if (absD64 < 2 || absD64 > long.MaxValue) return null;
        var d64 = effM64 < 0 ? -(long)absD64 : (long)absD64;
        if (!VerifySigned64(d64, magic, shift, addSubSign, addSignBit)) return null;
        return new BinaryExpr(CilOpCodes.Div, x, new ConstExpr(d64, ValueKind.I8), ValueKind.I8);
    }

    private static Expr? FindAndVerifyUnsignedDivisor(Expr x, ulong magic, int shift, bool addOverflow, ValueKind kind)
    {
        if (kind == ValueKind.I4)
        {
            var m32 = unchecked((uint)magic);
            var effM = addOverflow ? ((UInt128)m32 + ((UInt128)1 << 32)) : (UInt128)m32;
            if (effM == 0 || shift is < 0 or > 32) return null;
            var numer = (UInt128)1 << (32 + shift);
            var d = (numer + effM - 1) / effM;
            // Also check floor(numer / effM) in case divisor fits exact power-of-2-adjacent boundary.
            if (d >= 2 && d <= uint.MaxValue && VerifyUnsigned32((uint)d, m32, shift, addOverflow))
                return new BinaryExpr(CilOpCodes.Div_Un, x, new ConstExpr(unchecked((int)(uint)d), ValueKind.I4), ValueKind.I4);
            if (d > 2 && d - 1 <= uint.MaxValue && VerifyUnsigned32((uint)(d - 1), m32, shift, addOverflow))
                return new BinaryExpr(CilOpCodes.Div_Un, x, new ConstExpr(unchecked((int)(uint)(d - 1)), ValueKind.I4), ValueKind.I4);
            return null;
        }

        if (shift is < 0 or >= 64) return null;
        var effM64 = addOverflow ? ((UInt128)magic + ((UInt128)1 << 64)) : (UInt128)magic;
        if (effM64 == 0) return null;
        // Exact divisor recovery for 64-bit: 2^(64+shift) may exceed UInt128 (shift=63 => bit 127 fits!).
        var numer64 = (UInt128)1 << (64 + shift);
        var d64 = (numer64 + effM64 - 1) / effM64;
        if (d64 >= 2 && d64 <= ulong.MaxValue && VerifyUnsigned64((ulong)d64, magic, shift, addOverflow))
            return new BinaryExpr(CilOpCodes.Div_Un, x, new ConstExpr(unchecked((long)(ulong)d64), ValueKind.I8), ValueKind.I8);
        if (d64 > 2 && d64 - 1 <= ulong.MaxValue && VerifyUnsigned64((ulong)(d64 - 1), magic, shift, addOverflow))
            return new BinaryExpr(CilOpCodes.Div_Un, x, new ConstExpr(unchecked((long)(ulong)(d64 - 1)), ValueKind.I8), ValueKind.I8);
        return null;
    }

    /// <summary>
    /// Exact Hacker's Delight Ch. 10.3 verification for signed 32-bit magic division across
    /// all 2^32 inputs (mathematical proof + boundary checks).
    /// </summary>
    internal static bool VerifySigned32(int d, int magic, int shift, int addSubSign, bool addSignBit)
    {
        if (d is 0 or 1 or -1 || shift is < 0 or >= 32) return false;
        if (!addSignBit) return false;

        // Mathematical exactness proof (Hacker's Delight Theorem 10-1):
        // M = effective signed multiplier (fits in (-2^32, 2^32)).
        // For positive d: 2^(32+s) <= M*d < 2^(32+s) + 2^(32+s) / (2^31 - d) (conservative tight check: e = M*d - 2^(32+s) in [0, 2^s]).
        var effM = addSubSign switch
        {
            1 => (Int128)magic + ((Int128)1 << 32),
            -1 => (Int128)magic - ((Int128)1 << 32),
            _ => (Int128)magic,
        };
        var twoPow = (Int128)1 << (32 + shift);
        var absD = Math.Abs((long)d);
        if (d > 0)
        {
            if (effM <= 0) return false;
            var err = effM * absD - twoPow;
            var nc = ((long)1 << 31) - (long)(((ulong)1 << 31) % (ulong)absD) - 1;
            if (err <= 0 || err * nc >= twoPow) return false;
        }
        else
        {
            if (effM >= 0) return false;
            var err = (-effM) * absD - twoPow;
            var nc = ((long)1 << 31) - (long)(((ulong)1 << 31) % (ulong)absD) - 1;
            if (err <= 0 || err * nc >= twoPow) return false;
        }

        // Cross-check boundary vectors including d ± 1 and -d ± 1.
        foreach (var n in BoundaryS32)
            if (EvalSigned32(n, magic, shift, addSubSign) != n / d) return false;
        int[] near = [d - 1, d, d + 1, unchecked(-d - 1), unchecked(-d), unchecked(-d + 1)];
        foreach (var n in near)
            if (EvalSigned32(n, magic, shift, addSubSign) != n / d) return false;
        return true;
    }

    /// <summary>
    /// Exact Hacker's Delight Ch. 10.8 verification for unsigned 32-bit magic division across
    /// all 2^32 inputs (mathematical proof + boundary checks).
    /// </summary>
    internal static bool VerifyUnsigned32(uint d, uint magic, int shift, bool addOverflow)
    {
        if (d < 2 || shift is < 0 or > 32) return false;
        if (!addOverflow && shift == 32) return false;

        var effM = addOverflow ? (UInt128)magic + ((UInt128)1 << 32) : (UInt128)magic;
        var twoPow = (UInt128)1 << (32 + shift);
        var prod = effM * d;
        if (prod < twoPow) return false;
        var err = prod - twoPow;
        // Exactness over all 0 <= n < 2^32: error * n_max < 2^(32+shift), where n_max = nc for unsigned.
        var nc = ((ulong)1 << 32) - (uint)(((ulong)1 << 32) % d) - 1;
        if (err * nc >= twoPow) return false;

        foreach (var n in BoundaryU32)
            if (EvalUnsigned32(n, magic, shift, addOverflow) != n / d) return false;
        uint[] near = [d - 1, d, d + 1];
        foreach (var n in near)
            if (EvalUnsigned32(n, magic, shift, addOverflow) != n / d) return false;
        return true;
    }

    /// <summary>
    /// Exact Hacker's Delight verification for signed 64-bit magic division across all 2^64 inputs.
    /// </summary>
    internal static bool VerifySigned64(long d, long magic, int shift, int addSubSign, bool addSignBit)
    {
        if (d is 0 or 1 or -1 || shift is < 0 or >= 62 || !addSignBit) return false;
        var effM = addSubSign switch
        {
            1 => (Int128)magic + ((Int128)1 << 64),
            -1 => (Int128)magic - ((Int128)1 << 64),
            _ => (Int128)magic,
        };
        var twoPow = (Int128)1 << (64 + shift);
        var absD = (UInt128)(d < 0 ? -(Int128)d : (Int128)d);
        Int128 err;
        if (d > 0)
        {
            if (effM <= 0) return false;
            err = effM * (Int128)absD - twoPow;
        }
        else
        {
            if (effM >= 0) return false;
            err = (-effM) * (Int128)absD - twoPow;
        }
        if (err <= 0) return false;
        // Exact bound: err <= 2^shift ensures exactness for all 64-bit signed inputs (Hacker's Delight p. 207).
        var nc = (((UInt128)1 << 63) - (((UInt128)1 << 63) % absD)) - 1;
        if ((UInt128)err > (UInt128)twoPow / (nc + 1)) return false;

        foreach (var n in BoundaryS64)
            if (EvalSigned64(n, magic, shift, addSubSign) != n / d) return false;
        long[] near = [d - 1, d, d + 1, unchecked(-d - 1), unchecked(-d), unchecked(-d + 1)];
        foreach (var n in near)
            if (EvalSigned64(n, magic, shift, addSubSign) != n / d) return false;
        return true;
    }

    /// <summary>
    /// Exact Hacker's Delight verification for unsigned 64-bit magic division across all 2^64 inputs.
    /// </summary>
    internal static bool VerifyUnsigned64(ulong d, ulong magic, int shift, bool addOverflow)
    {
        if (d < 2 || shift is < 0 or >= 64) return false;
        // Check exactness via BigInteger-free UInt128: (2^64 + magic)*d - 2^(64+shift) must satisfy err * nc < 2^(64+shift).
        var twoPow = (UInt128)1 << (64 + shift);
        var effM = addOverflow ? (UInt128)magic + ((UInt128)1 << 64) : (UInt128)magic;
        // Compute effM * d and check no overflow above 2^(64+shift).
        var q = twoPow / d;
        var r = twoPow % d;
        var needed = r == 0 ? q : q + 1;
        if (effM != needed) return false;
        var err = r == 0 ? (UInt128)0 : (UInt128)d - r;
        var nc = (((UInt128)1 << 63) * 2) - ((((UInt128)1 << 63) * 2) % d) - 1;
        if (err > twoPow / (nc + 1)) return false;

        foreach (var n in BoundaryU64)
            if (EvalUnsigned64(n, magic, shift, addOverflow) != n / d) return false;
        ulong[] near = [d - 1, d, d + 1];
        foreach (var n in near)
            if (EvalUnsigned64(n, magic, shift, addOverflow) != n / d) return false;
        return true;
    }

    private static int EvalSigned32(int n, int magic, int shift, int addSubSign)
    {
        var hi = (int)(((long)n * (long)magic) >> 32);
        if (addSubSign == 1) hi = unchecked(hi + n);
        else if (addSubSign == -1) hi = unchecked(hi - n);
        var q = hi >> shift;
        return unchecked(q + (int)((uint)q >> 31));
    }

    private static uint EvalUnsigned32(uint n, uint magic, int shift, bool addOverflow)
    {
        var hi = (uint)(((ulong)n * magic) >> 32);
        if (!addOverflow) return hi >> shift;
        var t = unchecked((n - hi) >> 1);
        return unchecked(t + hi) >> (shift - 1);
    }

    private static long EvalSigned64(long n, long magic, int shift, int addSubSign)
    {
        var hi = (long)(((Int128)n * (Int128)magic) >> 64);
        if (addSubSign == 1) hi = unchecked(hi + n);
        else if (addSubSign == -1) hi = unchecked(hi - n);
        var q = hi >> shift;
        return unchecked(q + (long)((ulong)q >> 63));
    }

    private static ulong EvalUnsigned64(ulong n, ulong magic, int shift, bool addOverflow)
    {
        var hi = (ulong)(((UInt128)n * (UInt128)magic) >> 64);
        if (!addOverflow) return hi >> shift;
        var t = unchecked((n - hi) >> 1);
        return unchecked(t + hi) >> (shift - 1);
    }
}
