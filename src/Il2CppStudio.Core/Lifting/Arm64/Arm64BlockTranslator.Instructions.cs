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
    private void TranslateInstruction(EmitContext ctx, ulong pc, in Arm64Instruction ins, Arm64Block? curBlock = null)
    {
        var m = ins.Mnemonic;
        if (m is Arm64Mnemonic.NOP) return;

        switch (m)
        {
            case Arm64Mnemonic.ADRP:
            {
                var rd = RegOp(ins, 0);
                var lbl = (Arm64LabelOperand)ins.GetOperand(1);
                var page = unchecked((long)(((pc & ~0xFFFUL) + (ulong)lbl.Offset)));
                SetReg(rd, new ConstExpr(page, ValueKind.I8));
                return;
            }
            case Arm64Mnemonic.ADR:
            {
                var rd = RegOp(ins, 0);
                var lbl = (Arm64LabelOperand)ins.GetOperand(1);
                SetReg(rd, new ConstExpr(unchecked((long)pc + lbl.Offset), ValueKind.I8));
                return;
            }
            case Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (dst.Value.Kind == Arm64RegisterKind.SP) return;
                if (m == Arm64Mnemonic.MOV && ins.GetOperand(1).Kind == Arm64OperandKind.Register)
                {
                    var src = (Arm64RegisterOperand)ins.GetOperand(1);
                    if (src.Value.Kind == Arm64RegisterKind.SP) { SetReg(RegOp(ins, 0), new StackAddrPlaceholder(-_spDelta)); return; }
                    var srcVal = src.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed
                        ? ReadVectorLane(src)
                        : GetReg(src);
                    if (dst.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed)
                    {
                        SetVectorLane(dst, srcVal);
                        return;
                    }
                    SetReg(RegOp(ins, 0), NarrowIfW(dst, srcVal));
                    return;
                }
                var imm = ImmOp(ins, 1);
                if (m == Arm64Mnemonic.MOVN) imm = ~imm;
                if (ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Shift)
                    imm <<= ((Arm64ShiftOperand)ins.GetOperand(2)).Amount;
                SetReg(RegOp(ins, 0), new ConstExpr(imm, dst.Value.Kind == Arm64RegisterKind.W ? ValueKind.I4 : ValueKind.I8));
                return;
            }
            case Arm64Mnemonic.MOVI or Arm64Mnemonic.MVNI:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var imm = ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Immediate ? ImmOp(ins, 1) : 0;
                Counter($"arm64-vector-imm:{m.ToString().ToLowerInvariant()}"
                    + $":vkind={dst.Value.VKind}:count{dst.Value.ElementCount}"
                    + $":imm{(imm == 0 ? "zero" : imm is > 0 and <= 0xFF ? "byte" : $"other-pop{System.Numerics.BitOperations.PopCount((ulong)imm)}-bytes{Enumerable.Range(0, 8).Select(b => (imm >> (b * 8)) & 0xFF).Distinct().Count()}")}"
                    + $":ops{ins.OperandCount}"
                    + (ins.OperandCount >= 3
                        ? $":op2={ins.GetOperand(2).Kind}"
                          + (ins.GetOperand(2).Kind == Arm64OperandKind.Shift
                              ? $"-{((Arm64ShiftOperand)ins.GetOperand(2)).ShiftKind}-{((Arm64ShiftOperand)ins.GetOperand(2)).Amount}"
                              : "")
                        : ""));
                // A vector immediate is an exact constant: the
                // byte immediate shifted into each lane (inverted
                // for MVNI), or the decoder-expanded 64-bit pattern
                // for the D forms. Any form the lane proof does
                // not cover declines to visible residue instead of
                // silently dropping the definition, which would
                // leave later lane reads unknown or stale.
                var shift = 0;
                var shiftOk = true;
                if (ins.OperandCount >= 3)
                {
                    if (ins.GetOperand(2).Kind == Arm64OperandKind.Shift
                        && ((Arm64ShiftOperand)ins.GetOperand(2)).ShiftKind == Arm64ShiftKind.LSL)
                        shift = ((Arm64ShiftOperand)ins.GetOperand(2)).Amount;
                    else
                        shiftOk = false;
                }
                var words = shiftOk
                    ? VectorImmediateWords(dst.Value.VKind, dst.Value.ElementCount, imm, shift,
                        invert: m == Arm64Mnemonic.MVNI)
                    : null;
                if (words is null) goto default;
                Expr val = dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2
                    ? new PackedFloatsExpr(
                        new FloatExpr(BitConverter.UInt32BitsToSingle(words[0]), true),
                        new FloatExpr(BitConverter.UInt32BitsToSingle(words[1]), true), _f.Single)
                    : new VectorConstExpr(words, _f.Single);
                SetReg(Arm64Lifter.RegKey(dst), val);
                return;
            }
            case Arm64Mnemonic.DUP:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = (Arm64RegisterOperand)ins.GetOperand(1);
                var srcVal = srcOp.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed
                    ? ReadVectorLane(srcOp)
                    : GetReg(srcOp);
                if (srcVal is ConstExpr ce && dst.Value.VKind == Arm64RegisterVKind.S)
                    srcVal = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)ce.Value)), true);
                if (dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(srcVal, srcVal, _f.Single));
                    return;
                }
                if (dst.Value.VKind == Arm64RegisterVKind.S && srcVal is FloatExpr df)
                {
                    var bits = BitConverter.SingleToUInt32Bits((float)df.Value);
                    SetReg(Arm64Lifter.RegKey(dst), new VectorConstExpr([bits, bits, bits, bits], _f.Single));
                    return;
                }
                SetReg(Arm64Lifter.RegKey(dst), srcVal);
                return;
            }
            case Arm64Mnemonic.INS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = (Arm64RegisterOperand)ins.GetOperand(1);
                var val = srcOp.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed
                    ? ReadVectorLane(srcOp)
                    : GetReg(srcOp);
                SetVectorLane(dst, val);
                return;
            }
            case Arm64Mnemonic.MOVK:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var imm = ImmOp(ins, 1) & 0xFFFF;
                var shift = ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Shift
                    ? ((Arm64ShiftOperand)ins.GetOperand(2)).Amount : 0;
                var cur = GetReg(dst);
                if (cur is ConstExpr c)
                {
                    var mask = ~(0xFFFFL << shift);
                    SetReg(Arm64Lifter.RegKey(dst), new ConstExpr((c.Value & mask) | (imm << shift), c.Kind));
                }
                else
                    SetReg(Arm64Lifter.RegKey(dst), new BinaryExpr(CilOpCodes.Or, cur, new ConstExpr(imm << shift, cur.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), cur.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4));
                return;
            }
            case Arm64Mnemonic.FMOV:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = ins.GetOperand(1);
                var isDouble = dst.Value.VKind == Arm64RegisterVKind.D;
                if (srcOp.Kind == Arm64OperandKind.Immediate)
                {
                    var immOp = (Arm64ImmediateOperand)srcOp;
                    SetReg(Arm64Lifter.RegKey(dst), new FloatExpr(immOp.IsFloat ? immOp.ValueAsFloat : immOp.Value, !isDouble));
                    return;
                }
                if (srcOp.Kind == Arm64OperandKind.Register)
                {
                    var sv = GetReg((Arm64RegisterOperand)srcOp);
                    if (dst.Value.Kind is Arm64RegisterKind.X or Arm64RegisterKind.W)
                    {
                        if (sv is FloatExpr fe)
                            SetReg(Arm64Lifter.RegKey(dst), dst.Value.Kind == Arm64RegisterKind.X
                                ? new ConstExpr(BitConverter.DoubleToInt64Bits(fe.Value), ValueKind.I8)
                                : new ConstExpr(BitConverter.SingleToInt32Bits((float)fe.Value), ValueKind.I4));
                        else
                            SetReg(Arm64Lifter.RegKey(dst), sv);
                    }
                    else
                    {
                        if (sv is ConstExpr ce)
                            SetReg(Arm64Lifter.RegKey(dst), isDouble
                                ? new FloatExpr(BitConverter.Int64BitsToDouble(ce.Value), false)
                                : new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)ce.Value)), true));
                        else
                            SetReg(Arm64Lifter.RegKey(dst), sv);
                    }
                }
                return;
            }
            case Arm64Mnemonic.SXTW or Arm64Mnemonic.SXTH or Arm64Mnemonic.UXTH or Arm64Mnemonic.SXTB or Arm64Mnemonic.UXTB:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var src = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                if (m == Arm64Mnemonic.UXTB)
                {
                    SetReg(Arm64Lifter.RegKey(dst), new BinaryExpr(CilOpCodes.And, src, new ConstExpr(0xFF, ValueKind.I4), dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4));
                    return;
                }
                if (m == Arm64Mnemonic.UXTH)
                {
                    SetReg(Arm64Lifter.RegKey(dst), new BinaryExpr(CilOpCodes.And, src, new ConstExpr(0xFFFF, ValueKind.I4), dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4));
                    return;
                }
                var target = dst.Value.Kind == Arm64RegisterKind.X ? _f.Int64 : _f.Int32;
                SetReg(Arm64Lifter.RegKey(dst), new ConvExpr(src, target));
                return;
            }
            case Arm64Mnemonic.MVN or Arm64Mnemonic.NEG or Arm64Mnemonic.NEGS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var k = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                var src = ReadShifted(ins, 1);
                if (src.Kind != k) src = new ConvExpr(src, k == ValueKind.I8 ? _f.Int64 : _f.Int32);
                var expr = m == Arm64Mnemonic.MVN
                    ? (Expr)new UnaryExpr(CilOpCodes.Not, src)
                    : new UnaryExpr(CilOpCodes.Neg, src);
                SetReg(Arm64Lifter.RegKey(dst), expr);
                if (m == Arm64Mnemonic.NEGS) SetFlagCompare(new ConstExpr(0, k), src);
                return;
            }
            case Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UBFIZ or Arm64Mnemonic.SBFIZ or Arm64Mnemonic.BFI or Arm64Mnemonic.BFXIL:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var k = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                var bits = k == ValueKind.I8 ? 64 : 32;
                var src = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var lsb = (int)ImmOp(ins, 2);
                var width = (int)ImmOp(ins, 3);
                long mask = width >= bits ? -1L : unchecked((long)((1UL << width) - 1));
                Expr result;
                if (m == Arm64Mnemonic.UBFX)
                {
                    if (width == 32 && lsb is 0 or 32 && src.Kind == ValueKind.Struct && src.Type is not null
                        && _mem.TypeDefOf(src.Type) is >= 0 and var uTd
                        && _mem.StructField(src, uTd, lsb / 8, desiredSize: 4) is { } uf)
                    {
                        SetReg(Arm64Lifter.RegKey(dst), uf);
                        return;
                    }
                    var shifted = lsb > 0 ? new BinaryExpr(CilOpCodes.Shr_Un, src, new ConstExpr(lsb, ValueKind.I4), k) : src;
                    result = width < bits ? new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(mask, k), k) : shifted;
                }
                else if (m == Arm64Mnemonic.SBFX)
                {
                    var leftShift = Math.Max(0, bits - lsb - width);
                    var shl = leftShift > 0 ? new BinaryExpr(CilOpCodes.Shl, src, new ConstExpr(leftShift, ValueKind.I4), k) : src;
                    var rightShift = Math.Max(0, bits - width);
                    result = rightShift > 0 ? new BinaryExpr(CilOpCodes.Shr, shl, new ConstExpr(rightShift, ValueKind.I4), k) : shl;
                }
                else if (m is Arm64Mnemonic.UBFIZ or Arm64Mnemonic.SBFIZ)
                {
                    var masked = width < bits ? new BinaryExpr(CilOpCodes.And, src, new ConstExpr(mask, k), k) : src;
                    result = lsb > 0 ? new BinaryExpr(CilOpCodes.Shl, masked, new ConstExpr(lsb, ValueKind.I4), k) : masked;
                }
                else if (m == Arm64Mnemonic.BFI)
                {
                    var dstVal = GetReg(dst);
                    var clearMask = ~(mask << lsb);
                    var cleared = new BinaryExpr(CilOpCodes.And, dstVal, new ConstExpr(clearMask, k), k);
                    var piece = new BinaryExpr(CilOpCodes.And, src, new ConstExpr(mask, k), k);
                    if (lsb > 0) piece = new BinaryExpr(CilOpCodes.Shl, piece, new ConstExpr(lsb, ValueKind.I4), k);
                    result = new BinaryExpr(CilOpCodes.Or, cleared, piece, k);
                }
                else // BFXIL
                {
                    var dstVal = GetReg(dst);
                    var cleared = new BinaryExpr(CilOpCodes.And, dstVal, new ConstExpr(~mask, k), k);
                    var shifted = lsb > 0 ? new BinaryExpr(CilOpCodes.Shr_Un, src, new ConstExpr(lsb, ValueKind.I4), k) : src;
                    var piece = new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(mask, k), k);
                    result = new BinaryExpr(CilOpCodes.Or, cleared, piece, k);
                }
                SetReg(Arm64Lifter.RegKey(dst), result);
                return;
            }
            case Arm64Mnemonic.SMULL or Arm64Mnemonic.UMULL or Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var isSigned = m is Arm64Mnemonic.SMULL or Arm64Mnemonic.SMADDL;
                var convType = isSigned ? _f.Int64 : _f.UInt64;
                var prod = new BinaryExpr(CilOpCodes.Mul,
                    new ConvExpr(GetReg((Arm64RegisterOperand)ins.GetOperand(1)), convType),
                    new ConvExpr(GetReg((Arm64RegisterOperand)ins.GetOperand(2)), convType), ValueKind.I8);
                if (m is Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL)
                {
                    var ra = GetReg((Arm64RegisterOperand)ins.GetOperand(3));
                    SetReg(Arm64Lifter.RegKey(dst), new BinaryExpr(CilOpCodes.Add, ra, prod, ValueKind.I8));
                }
                else
                    SetReg(Arm64Lifter.RegKey(dst), prod);
                return;
            }
            case Arm64Mnemonic.ADD or Arm64Mnemonic.ADDS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var lhs = (Arm64RegisterOperand)ins.GetOperand(1);
                if (dst.Value.Kind == Arm64RegisterKind.SP && lhs.Value.Kind == Arm64RegisterKind.SP)
                {
                    _spDelta -= ImmOp(ins, 2);
                    return;
                }
                var leftVal = lhs.Value.Kind == Arm64RegisterKind.SP ? new StackAddrPlaceholder(-_spDelta) : GetReg(lhs);
                if (ins.GetOperand(2).Kind == Arm64OperandKind.Immediate)
                {
                    var disp = ImmOp(ins, 2);
                    if (ins.OperandCount >= 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Shift)
                        disp <<= ((Arm64ShiftOperand)ins.GetOperand(3)).Amount;
                    if (leftVal is ConstExpr baseC)
                    {
                        var addr = unchecked(baseC.Value + disp);
                        var ck = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                        if (ResolveUsageAt(unchecked((ulong)addr)) is { } uExpr)
                        {
                            SetReg(Arm64Lifter.RegKey(dst), uExpr);
                            if (m == Arm64Mnemonic.ADDS) SetFlagResult(new ConstExpr(addr, ck), logical: false);
                            return;
                        }
                        SetReg(Arm64Lifter.RegKey(dst), new ConstExpr(addr, ck));
                        if (m == Arm64Mnemonic.ADDS) SetFlagResult(new ConstExpr(addr, ck), logical: false);
                        return;
                    }
                    if (leftVal is StackAddrPlaceholder sp)
                    {
                        SetReg(Arm64Lifter.RegKey(dst), new StackAddrPlaceholder(sp.Key + disp));
                        if (m == Arm64Mnemonic.ADDS) SetFlagUnknown();
                        return;
                    }
                    if (TryResolveArrayElementAddress(leftVal, disp) is { } aea)
                    {
                        SetReg(Arm64Lifter.RegKey(dst), aea);
                        if (m == Arm64Mnemonic.ADDS) SetFlagUnknown();
                        return;
                    }
                    if (_mem.ResolveFieldAddress(leftVal, disp) is { } fa)
                    {
                        SetReg(Arm64Lifter.RegKey(dst), fa);
                        if (m == Arm64Mnemonic.ADDS) SetFlagUnknown();
                        return;
                    }
                    var k = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                    var res = new BinaryExpr(CilOpCodes.Add, leftVal, new ConstExpr(disp, k), k);
                    SetReg(Arm64Lifter.RegKey(dst), res);
                    if (m == Arm64Mnemonic.ADDS) SetFlagResult(res, logical: false);
                    return;
                }
                var rhs = ReadShifted(ins, 2);
                var kind = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                // A stack address plus a proven constant is the stack
                // address at the displaced slot, exactly as the
                // immediate form already folds; leaving it as binary
                // arithmetic loses the slot identity every later
                // binding proof keys on.
                if (leftVal is StackAddrPlaceholder addSp && rhs is ConstExpr addConst)
                {
                    SetReg(Arm64Lifter.RegKey(dst),
                        new StackAddrPlaceholder(addSp.Key + addConst.Value));
                    if (m == Arm64Mnemonic.ADDS) SetFlagUnknown();
                    return;
                }
                if (rhs is StackAddrPlaceholder addSpR && leftVal is ConstExpr addConstL)
                {
                    SetReg(Arm64Lifter.RegKey(dst),
                        new StackAddrPlaceholder(addSpR.Key + addConstL.Value));
                    if (m == Arm64Mnemonic.ADDS) SetFlagUnknown();
                    return;
                }
                var sum = new BinaryExpr(CilOpCodes.Add, leftVal, rhs, kind);
                SetReg(Arm64Lifter.RegKey(dst), sum);
                if (m == Arm64Mnemonic.ADDS) SetFlagResult(sum, logical: false);
                return;
            }
            case Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var lhs = (Arm64RegisterOperand)ins.GetOperand(1);
                if (dst.Value.Kind == Arm64RegisterKind.SP && lhs.Value.Kind == Arm64RegisterKind.SP)
                {
                    _spDelta += ImmOp(ins, 2);
                    return;
                }
                if (dst.IsZeroRegister && m == Arm64Mnemonic.SUBS)
                {
                    _flagKind = FlagKind.Compare;
                    _flagLeft = GetReg(lhs);
                    _flagRight = ReadShifted(ins, 2);
                    _flagPrior = null;
                    return;
                }
                var leftVal = GetReg(lhs);
                var rightVal = ReadShifted(ins, 2);
                var kind = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                // Stack address minus a proven constant folds to the
                // displaced slot (see the add form); a non-constant
                // subtrahend is real arithmetic and stays binary.
                if (leftVal is StackAddrPlaceholder subSp && rightVal is ConstExpr subConst)
                {
                    SetReg(Arm64Lifter.RegKey(dst),
                        new StackAddrPlaceholder(subSp.Key - subConst.Value));
                    if (m == Arm64Mnemonic.SUBS) SetFlagUnknown();
                    return;
                }
                var diff = new BinaryExpr(CilOpCodes.Sub, leftVal, rightVal, kind);
                SetReg(Arm64Lifter.RegKey(dst), diff);
                if (m == Arm64Mnemonic.SUBS) SetFlagCompare(leftVal, rightVal);
                return;
            }
            case Arm64Mnemonic.MUL or Arm64Mnemonic.SDIV or Arm64Mnemonic.UDIV
                or Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.BIC or Arm64Mnemonic.BICS
                or Arm64Mnemonic.ORR or Arm64Mnemonic.ORN or Arm64Mnemonic.EOR or Arm64Mnemonic.EON
                or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.ROR:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (dst.IsZeroRegister && m == Arm64Mnemonic.ANDS)
                {
                    _flagKind = FlagKind.Test;
                    _flagLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                    _flagRight = ReadShifted(ins, 2);
                    _flagPrior = null;
                    return;
                }
                var l = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var r = ReadShifted(ins, 2);
                var kind = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                if (m is Arm64Mnemonic.BIC or Arm64Mnemonic.BICS or Arm64Mnemonic.ORN or Arm64Mnemonic.EON)
                {
                    if (r.Kind != kind) r = new ConvExpr(r, kind == ValueKind.I8 ? _f.Int64 : _f.Int32);
                    var combOp = m switch
                    {
                        Arm64Mnemonic.ORN => CilOpCodes.Or,
                        Arm64Mnemonic.EON => CilOpCodes.Xor,
                        _ => CilOpCodes.And,
                    };
                    var bitRes = new BinaryExpr(combOp, l, new UnaryExpr(CilOpCodes.Not, r), kind);
                    SetReg(Arm64Lifter.RegKey(dst), bitRes);
                    if (m == Arm64Mnemonic.BICS) SetFlagResult(bitRes, logical: true);
                    return;
                }
                if (m == Arm64Mnemonic.ROR)
                {
                    var bits = kind == ValueKind.I8 ? 64 : 32;
                    var invSh = new BinaryExpr(CilOpCodes.Sub, new ConstExpr(bits, ValueKind.I4), r, ValueKind.I4);
                    var rorRes = new BinaryExpr(CilOpCodes.Or,
                        new BinaryExpr(CilOpCodes.Shr_Un, l, r, kind),
                        new BinaryExpr(CilOpCodes.Shl, l, invSh, kind), kind);
                    SetReg(Arm64Lifter.RegKey(dst), rorRes);
                    return;
                }
                if (m == Arm64Mnemonic.ORR && l is RodataTableLookupExpr tl && r is RodataTableLookupExpr tr
                    && SameValue(tl.Index, tr.Index) && tl.Values.Length == tr.Values.Length && !tl.IsFloat && !tr.IsFloat)
                {
                    var combined = new long[tl.Values.Length];
                    for (var vi = 0; vi < combined.Length; vi++) combined[vi] = tl.Values[vi] | tr.Values[vi];
                    SetReg(Arm64Lifter.RegKey(dst), new RodataTableLookupExpr(tl.Index, combined, Math.Max(tl.Size, tr.Size), false, tl.Type!, _body));
                    return;
                }
                if (m == Arm64Mnemonic.LSR && r is ConstExpr { Value: 32 } && l.Kind == ValueKind.Struct && l.Type is not null
                    && _mem.TypeDefOf(l.Type) is >= 0 and var sTd
                    && _mem.StructField(l, sTd, 4, desiredSize: 4) is { } hiField)
                {
                    SetReg(Arm64Lifter.RegKey(dst), hiField);
                    return;
                }
                var cil = m switch
                {
                    Arm64Mnemonic.MUL => CilOpCodes.Mul,
                    Arm64Mnemonic.SDIV => CilOpCodes.Div,
                    Arm64Mnemonic.UDIV => CilOpCodes.Div_Un,
                    Arm64Mnemonic.AND or Arm64Mnemonic.ANDS => CilOpCodes.And,
                    Arm64Mnemonic.ORR => CilOpCodes.Or,
                    Arm64Mnemonic.EOR => CilOpCodes.Xor,
                    Arm64Mnemonic.LSL => CilOpCodes.Shl,
                    Arm64Mnemonic.ASR => CilOpCodes.Shr,
                    _ => CilOpCodes.Shr_Un,
                };
                var res = new BinaryExpr(cil, l, r, kind);
                SetReg(Arm64Lifter.RegKey(dst), res);
                if (m == Arm64Mnemonic.ANDS) SetFlagResult(res, logical: true);
                return;
            }
            case Arm64Mnemonic.MADD or Arm64Mnemonic.MSUB:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var rn = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var rm = GetReg((Arm64RegisterOperand)ins.GetOperand(2));
                var ra = GetReg((Arm64RegisterOperand)ins.GetOperand(3));
                var k = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                var prod = new BinaryExpr(CilOpCodes.Mul, rn, rm, k);
                if (ins.GetOperand(3) is var op3 && op3.Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)op3).IsZeroRegister)
                    SetReg(Arm64Lifter.RegKey(dst), m == Arm64Mnemonic.MSUB ? new UnaryExpr(CilOpCodes.Neg, prod) : prod);
                else
                    SetReg(Arm64Lifter.RegKey(dst), m == Arm64Mnemonic.MADD
                        ? new BinaryExpr(CilOpCodes.Add, ra, prod, k)
                        : new BinaryExpr(CilOpCodes.Sub, ra, prod, k));
                return;
            }
            case Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB or Arm64Mnemonic.FMUL or Arm64Mnemonic.FDIV
                or Arm64Mnemonic.FNMUL:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var cil = m switch
                {
                    Arm64Mnemonic.FADD => CilOpCodes.Add,
                    Arm64Mnemonic.FSUB => CilOpCodes.Sub,
                    Arm64Mnemonic.FDIV => CilOpCodes.Div,
                    _ => CilOpCodes.Mul,
                };
                // FNMUL is the negated product; every other form here is
                // the plain binary operation, lane-wise for a packed pair.
                Expr Wrap(Expr e) => m == Arm64Mnemonic.FNMUL ? new UnaryExpr(CilOpCodes.Neg, e) : e;
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    var (l0, l1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    var (r0, r1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        Wrap(new BinaryExpr(cil, l0, r0, ValueKind.R4)),
                        Wrap(new BinaryExpr(cil, l1, r1, ValueKind.R4)),
                        _f.Single));
                    return;
                }
                var kind = dst.Value.VKind == Arm64RegisterVKind.D ? ValueKind.R8 : ValueKind.R4;
                var l = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var r = GetReg((Arm64RegisterOperand)ins.GetOperand(2));
                SetReg(Arm64Lifter.RegKey(dst), Wrap(new BinaryExpr(cil, l, r, kind)));
                return;
            }
            case Arm64Mnemonic.FMADD or Arm64Mnemonic.FMSUB
                or Arm64Mnemonic.FNMADD or Arm64Mnemonic.FNMSUB:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var kind = dst.Value.VKind == Arm64RegisterVKind.D ? ValueKind.R8 : ValueKind.R4;
                var prod = new BinaryExpr(CilOpCodes.Mul, GetReg((Arm64RegisterOperand)ins.GetOperand(1)), GetReg((Arm64RegisterOperand)ins.GetOperand(2)), kind);
                var ra = GetReg((Arm64RegisterOperand)ins.GetOperand(3));
                // FMADD acc+a*b, FMSUB acc-a*b, FNMADD -(acc+a*b),
                // FNMSUB a*b-acc. The fused single rounding is not
                // representable in CIL; the algebraic form is exact.
                SetReg(Arm64Lifter.RegKey(dst), m switch
                {
                    Arm64Mnemonic.FMADD => new BinaryExpr(CilOpCodes.Add, prod, ra, kind),
                    Arm64Mnemonic.FMSUB => new BinaryExpr(CilOpCodes.Sub, ra, prod, kind),
                    Arm64Mnemonic.FNMADD => new UnaryExpr(CilOpCodes.Neg,
                        new BinaryExpr(CilOpCodes.Add, prod, ra, kind)),
                    _ => new BinaryExpr(CilOpCodes.Sub, prod, ra, kind),
                });
                return;
            }
            case Arm64Mnemonic.FADDP:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (ins.OperandCount == 2 && dst.Value.Kind == Arm64RegisterKind.VScalar
                    && dst.Value.VKind == Arm64RegisterVKind.S)
                {
                    // Scalar pairwise add: sD = vN.s[0] + vN.s[1].
                    var (l0, l1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    SetReg(Arm64Lifter.RegKey(dst),
                        new BinaryExpr(CilOpCodes.Add, l0, l1, ValueKind.R4));
                    return;
                }
                if (ins.OperandCount == 3
                    && dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    // Vector pairwise add: lane0 = n0+n1, lane1 = m0+m1.
                    var (n0, n1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    var (m0, m1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        new BinaryExpr(CilOpCodes.Add, n0, n1, ValueKind.R4),
                        new BinaryExpr(CilOpCodes.Add, m0, m1, ValueKind.R4),
                        _f.Single));
                    return;
                }
                // Wider arrangements have no lane model here; keep the
                // residue visible and clobber the destination.
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}",
                    dst.Value.VKind == Arm64RegisterVKind.D ? ValueKind.R8 : ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.FMLA or Arm64Mnemonic.FMLS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcA = (Arm64RegisterOperand)ins.GetOperand(1);
                var srcB = (Arm64RegisterOperand)ins.GetOperand(2);
                if (ins.OperandCount == 3
                    && dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2
                    && srcA.Value.Kind is not (Arm64RegisterKind.VIndexed
                        or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed)
                    && srcB.Value.Kind is not (Arm64RegisterKind.VIndexed
                        or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed))
                {
                    // Accumulator form, lane-wise: dst += a*b (FMLA) or
                    // dst -= a*b (FMLS). By-element forms decline below.
                    var (d0, d1) = ReadTwoFloatLanes(dst);
                    var (a0, a1) = ReadTwoFloatLanes(srcA);
                    var (b0, b1) = ReadTwoFloatLanes(srcB);
                    var cil = m == Arm64Mnemonic.FMLA ? CilOpCodes.Add : CilOpCodes.Sub;
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        new BinaryExpr(cil, d0,
                            new BinaryExpr(CilOpCodes.Mul, a0, b0, ValueKind.R4), ValueKind.R4),
                        new BinaryExpr(cil, d1,
                            new BinaryExpr(CilOpCodes.Mul, a1, b1, ValueKind.R4), ValueKind.R4),
                        _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.REV64:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (ins.OperandCount == 2
                    && dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    // Reversing the two 32-bit elements in the 64-bit
                    // lane swaps the proven pair.
                    var (l0, l1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(l1, l0, _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.FCMGT or Arm64Mnemonic.FCMGE or Arm64Mnemonic.FCMEQ:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2
                    && ins.OperandCount == 3)
                {
                    // Each lane is all-ones when the ordered comparison
                    // holds and zero otherwise: the negated boolean.
                    var cond = m switch
                    {
                        Arm64Mnemonic.FCMGT => Condition.Gt,
                        Arm64Mnemonic.FCMGE => Condition.Ge,
                        _ => Condition.Eq,
                    };
                    var (l0, l1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    Expr r0, r1;
                    if (ins.GetOperand(2).Kind == Arm64OperandKind.Register)
                        (r0, r1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    else
                        (r0, r1) = (new FloatExpr(0, true), new FloatExpr(0, true));
                    Expr Mask(Expr l, Expr r) => new BitCastExpr(
                        new BinaryExpr(CilOpCodes.Sub, new ConstExpr(0, ValueKind.I4),
                            new CompareExpr(cond, l, r), ValueKind.I4), _f.Single);
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        Mask(l0, r0), Mask(l1, r1), _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.BIT or Arm64Mnemonic.BIF or Arm64Mnemonic.BSL:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                // The 8-byte arrangement is exactly the two proven
                // 32-bit lanes; the 16-byte form has unmodelled upper
                // lanes and declines.
                var twoLanes = dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && ((dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                        || (dst.Value.VKind == Arm64RegisterVKind.B && dst.Value.ElementCount == 8));
                if (ins.OperandCount == 3 && twoLanes)
                {
                    var (d0, d1) = ReadTwoFloatLanes(dst);
                    var (a0, a1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    var (b0, b1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    Expr Bits(Expr e) => e.Kind == ValueKind.I4 ? e : new BitCastExpr(e, _f.Int32);
                    Expr Select(Expr d, Expr a, Expr b)
                    {
                        // BIT takes a where b's bits are set, BIF takes
                        // a where b's bits are clear, BSL takes a where
                        // the old destination's bits are set and b
                        // elsewhere. All three are exact lane bit mixes.
                        var (take, keep, mask) = m switch
                        {
                            Arm64Mnemonic.BIT => (a, d, b),
                            Arm64Mnemonic.BIF => (d, a, b),
                            _ => (a, b, d),
                        };
                        var bits = new BinaryExpr(CilOpCodes.Or,
                            new BinaryExpr(CilOpCodes.And, Bits(take), Bits(mask), ValueKind.I4),
                            new BinaryExpr(CilOpCodes.And, Bits(keep),
                                new UnaryExpr(CilOpCodes.Not, Bits(mask)), ValueKind.I4),
                            ValueKind.I4);
                        return new BitCastExpr(bits, _f.Single);
                    }
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        Select(d0, a0, b0), Select(d1, a1, b1), _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.EXT:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var imm = ins.OperandCount == 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Immediate
                    ? ((Arm64ImmediateOperand)ins.GetOperand(3)).Value : -1;
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.B && dst.Value.ElementCount == 8
                    && imm is 0 or 4)
                {
                    // Only lane-aligned extracts keep both proven
                    // 32-bit lanes; other byte offsets straddle them.
                    var (a0, a1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    var (b0, _) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    SetReg(Arm64Lifter.RegKey(dst), imm == 0
                        ? new PackedFloatsExpr(a0, a1, _f.Single)
                        : new PackedFloatsExpr(a1, b0, _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.CMGT or Arm64Mnemonic.CMGE or Arm64Mnemonic.CMEQ
                or Arm64Mnemonic.CMLT or Arm64Mnemonic.CMLE:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2
                    && ins.OperandCount == 3
                    && ins.GetOperand(2).Kind == Arm64OperandKind.Register)
                {
                    // Signed lane compares producing all-ones or zero
                    // mask lanes, over the lanes' raw 32-bit values.
                    var cond = m switch
                    {
                        Arm64Mnemonic.CMGT => Condition.Gt,
                        Arm64Mnemonic.CMGE => Condition.Ge,
                        Arm64Mnemonic.CMLT => Condition.Lt,
                        Arm64Mnemonic.CMLE => Condition.Le,
                        _ => Condition.Eq,
                    };
                    var (l0, l1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(1));
                    var (r0, r1) = ReadTwoFloatLanes((Arm64RegisterOperand)ins.GetOperand(2));
                    Expr Bits(Expr e) => e.Kind == ValueKind.I4 ? e : new BitCastExpr(e, _f.Int32);
                    Expr Mask(Expr l, Expr r) => new BitCastExpr(
                        new BinaryExpr(CilOpCodes.Sub, new ConstExpr(0, ValueKind.I4),
                            new CompareExpr(cond, Bits(l), Bits(r)), ValueKind.I4), _f.Single);
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(
                        Mask(l0, r0), Mask(l1, r1), _f.Single));
                    return;
                }
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                SetReg(Arm64Lifter.RegKey(dst), new NativeExpr($"unhandled:{m}", ValueKind.R4));
                return;
            }
            case Arm64Mnemonic.FNEG:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = (Arm64RegisterOperand)ins.GetOperand(1);
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    var (l0, l1) = ReadTwoFloatLanes(srcOp);
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(new UnaryExpr(CilOpCodes.Neg, l0), new UnaryExpr(CilOpCodes.Neg, l1), _f.Single));
                    return;
                }
                SetReg(RegOp(ins, 0), new UnaryExpr(CilOpCodes.Neg, GetReg(srcOp)));
                return;
            }
            case Arm64Mnemonic.FABS:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = (Arm64RegisterOperand)ins.GetOperand(1);
                if (dst.Value.Kind is Arm64RegisterKind.VPacked or Arm64RegisterKind.V
                    && dst.Value.VKind == Arm64RegisterVKind.S && dst.Value.ElementCount == 2)
                {
                    var (l0, l1) = ReadTwoFloatLanes(srcOp);
                    SetReg(Arm64Lifter.RegKey(dst), new PackedFloatsExpr(new MathCallExpr("Abs", _f.Single, l0), new MathCallExpr("Abs", _f.Single, l1), _f.Single));
                    return;
                }
                var t = dst.Value.VKind == Arm64RegisterVKind.D ? _f.Double : _f.Single;
                SetReg(Arm64Lifter.RegKey(dst), new MathCallExpr("Abs", t, GetReg(srcOp)));
                return;
            }
            case Arm64Mnemonic.FABD:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var isD = dst.Value.VKind == Arm64RegisterVKind.D;
                var kind = isD ? ValueKind.R8 : ValueKind.R4;
                var diff = new BinaryExpr(CilOpCodes.Sub, GetReg((Arm64RegisterOperand)ins.GetOperand(1)), GetReg((Arm64RegisterOperand)ins.GetOperand(2)), kind);
                SetReg(Arm64Lifter.RegKey(dst), new MathCallExpr("Abs", isD ? _f.Double : _f.Single, diff));
                return;
            }
            case Arm64Mnemonic.FMIN or Arm64Mnemonic.FMAX or Arm64Mnemonic.FMINNM or Arm64Mnemonic.FMAXNM:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var isD = dst.Value.VKind == Arm64RegisterVKind.D;
                var fnName = m is Arm64Mnemonic.FMIN or Arm64Mnemonic.FMINNM ? "Min" : "Max";
                SetReg(Arm64Lifter.RegKey(dst), new MathCallExpr(fnName, isD ? _f.Double : _f.Single,
                    GetReg((Arm64RegisterOperand)ins.GetOperand(1)), GetReg((Arm64RegisterOperand)ins.GetOperand(2))));
                return;
            }
            case Arm64Mnemonic.FRINTM or Arm64Mnemonic.FRINTP or Arm64Mnemonic.FRINTN or Arm64Mnemonic.FRINTZ or Arm64Mnemonic.FRINTA:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var isD = dst.Value.VKind == Arm64RegisterVKind.D;
                var arg = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var fnName = m switch { Arm64Mnemonic.FRINTM => "Floor", Arm64Mnemonic.FRINTP => "Ceiling", Arm64Mnemonic.FRINTN or Arm64Mnemonic.FRINTA => "Round", _ => "Truncate" };
                Expr call = new MathCallExpr(fnName, _f.Double, isD ? arg : new ConvExpr(arg, _f.Double))
                {
                    RoundAwayFromZero = m == Arm64Mnemonic.FRINTA,
                };
                SetReg(Arm64Lifter.RegKey(dst), isD ? call : new ConvExpr(call, _f.Single));
                return;
            }
            case Arm64Mnemonic.FSQRT:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var isD = dst.Value.VKind == Arm64RegisterVKind.D;
                var arg = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                Expr sqrt = new MathCallExpr("Sqrt", _f.Double, isD ? arg : new ConvExpr(arg, _f.Double));
                SetReg(Arm64Lifter.RegKey(dst), isD ? sqrt : new ConvExpr(sqrt, _f.Single));
                return;
            }
            case Arm64Mnemonic.SCVTF or Arm64Mnemonic.UCVTF or Arm64Mnemonic.FCVTZS or Arm64Mnemonic.FCVTZU
                or Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU or Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU
                or Arm64Mnemonic.FCVTNS or Arm64Mnemonic.FCVTNU or Arm64Mnemonic.FCVTAS or Arm64Mnemonic.FCVTAU
                or Arm64Mnemonic.FCVT:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var srcOp = (Arm64RegisterOperand)ins.GetOperand(1);
                var srcExpr = GetReg(srcOp);
                if (m is Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU or Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU
                    or Arm64Mnemonic.FCVTNS or Arm64Mnemonic.FCVTNU or Arm64Mnemonic.FCVTAS or Arm64Mnemonic.FCVTAU)
                {
                    var fn = m is Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU ? "Ceiling"
                        : m is Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU ? "Floor"
                        : "Round";
                    var srcDouble = srcOp.Value.VKind == Arm64RegisterVKind.D ? srcExpr : new ConvExpr(srcExpr, _f.Double);
                    var rounded = new MathCallExpr(fn, _f.Double, srcDouble)
                    {
                        RoundAwayFromZero = m is Arm64Mnemonic.FCVTAS or Arm64Mnemonic.FCVTAU,
                    };
                    SetReg(Arm64Lifter.RegKey(dst), new ConvExpr(rounded, dst.Value.Kind == Arm64RegisterKind.X ? _f.Int64 : _f.Int32));
                    return;
                }
                var target = m is Arm64Mnemonic.FCVTZS or Arm64Mnemonic.FCVTZU
                    ? (dst.Value.Kind == Arm64RegisterKind.X ? _f.Int64 : _f.Int32)
                    : (dst.Value.VKind == Arm64RegisterVKind.D ? _f.Double : _f.Single);
                SetReg(Arm64Lifter.RegKey(dst), new ConvExpr(srcExpr, target));
                return;
            }
            case Arm64Mnemonic.CMP:
                _flagKind = FlagKind.Compare;
                _flagLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                _flagRight = ReadShifted(ins, 1);
                _flagPrior = null;
                return;
            case Arm64Mnemonic.CCMP or Arm64Mnemonic.CCMN:
            {
                // Conditional compare/add: flags are the new
                // compare's when the prior condition holds, else
                // the NZCV immediate. Both halves are retained
                // exactly; an inexact prior declines to unknown.
                var ccLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                var ccRight = ReadOpOrImm(ins, 1);
                var ccNzcv = (int)ImmOp(ins, 2);
                var ccCond = ((Arm64EnumOperand)ins.GetOperand(3)).AsConditional;
                if (m == Arm64Mnemonic.CCMP)
                    SetConditionalFlags(FlagKind.ConditionalCompare, ccLeft, ccRight, ccCond, ccNzcv);
                else
                {
                    var ccSum = new BinaryExpr(CilOpCodes.Add, ccLeft, ccRight,
                        ccLeft.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                    SetConditionalFlags(FlagKind.ConditionalAdd, ccSum, ZeroLike(ccSum), ccCond, ccNzcv);
                }
                return;
            }
            case Arm64Mnemonic.CMN:
            {
                // Flags come from the sum; only its sign/zero are modeled exactly.
                var cmnLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                var cmnRight = ReadShifted(ins, 1);
                SetFlagResult(new BinaryExpr(CilOpCodes.Add, cmnLeft, cmnRight,
                    cmnLeft.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), logical: false);
                return;
            }
            case Arm64Mnemonic.TST:
                _flagKind = FlagKind.Test;
                _flagLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                _flagRight = ReadShifted(ins, 1);
                _flagPrior = null;
                return;
            case Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE:
                _flagKind = FlagKind.FloatCompare;
                _flagLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                _flagRight = ReadOpOrImm(ins, 1);
                _flagPrior = null;
                return;
            case Arm64Mnemonic.FCCMP or Arm64Mnemonic.FCCMPE:
            {
                var fcLeft = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                var fcRight = ReadOpOrImm(ins, 1);
                SetConditionalFlags(FlagKind.ConditionalFloatCompare, fcLeft, fcRight,
                    ((Arm64EnumOperand)ins.GetOperand(3)).AsConditional, (int)ImmOp(ins, 2));
                return;
            }
            case Arm64Mnemonic.CSET:
            {
                var dst = RegOp(ins, 0);
                var cond = ((Arm64EnumOperand)ins.GetOperand(1)).AsConditional;
                // Inline sealed-type test: cset over exact descriptor
                // equality is the isinst result as a boolean.
                if (TryResolveExactKlassFlagCompare(cond, out var castObj, out var castTarget, out var castEqual))
                {
                    SetReg(dst, new CompareExpr(
                        castEqual ? Condition.Ne : Condition.Eq,
                        new IsInstExpr(castObj, castTarget), new ConstExpr(0, ValueKind.I4)));
                    return;
                }
                SetReg(dst, BuildFlagCompare(cond));
                return;
            }
            case Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var cond = ((Arm64EnumOperand)ins.GetOperand(2)).AsConditional;
                var srcVal = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var k = dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4;
                Expr vTrue = m switch
                {
                    Arm64Mnemonic.CINC => srcVal is ConstExpr ci ? new ConstExpr(ci.Value + 1, ci.Kind) : new BinaryExpr(CilOpCodes.Add, srcVal, new ConstExpr(1, k), k),
                    Arm64Mnemonic.CINV => srcVal is ConstExpr civ ? new ConstExpr(~civ.Value, civ.Kind) : new UnaryExpr(CilOpCodes.Not, srcVal),
                    _ => srcVal is ConstExpr cn ? new ConstExpr(-cn.Value, cn.Kind) : new UnaryExpr(CilOpCodes.Neg, srcVal),
                };
                EmitCondSelect(ctx, dst, BuildFlagCompare(cond), vTrue, srcVal);
                return;
            }
            case Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG or Arm64Mnemonic.FCSEL:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var cond = ((Arm64EnumOperand)ins.GetOperand(3)).AsConditional;
                var vTrue = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                var vFalse = GetReg((Arm64RegisterOperand)ins.GetOperand(2));
                if (m == Arm64Mnemonic.CSINC) vFalse = vFalse is ConstExpr fc ? new ConstExpr(fc.Value + 1, fc.Kind) : new BinaryExpr(CilOpCodes.Add, vFalse, new ConstExpr(1, vFalse.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), vFalse.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                else if (m == Arm64Mnemonic.CSINV) vFalse = vFalse is ConstExpr fc2 ? new ConstExpr(~fc2.Value, fc2.Kind) : new UnaryExpr(CilOpCodes.Not, vFalse);
                else if (m == Arm64Mnemonic.CSNEG) vFalse = vFalse is ConstExpr fc3 ? new ConstExpr(-fc3.Value, fc3.Kind) : new UnaryExpr(CilOpCodes.Neg, vFalse);
                // Inline sealed-type test: selecting the object or null
                // on exact descriptor equality is exactly `obj as T`.
                if (m == Arm64Mnemonic.CSEL
                    && TryResolveExactKlassFlagCompare(cond, out var castObj, out var castTarget, out var castEqual))
                {
                    var trueIsObj = MemoryResolver.SameCastValue(vTrue, castObj);
                    var falseIsObj = MemoryResolver.SameCastValue(vFalse, castObj);
                    var trueIsNull = vTrue is ConstExpr { Value: 0 };
                    var falseIsNull = vFalse is ConstExpr { Value: 0 };
                    if ((castEqual && trueIsObj && falseIsNull)
                        || (!castEqual && trueIsNull && falseIsObj))
                    {
                        SetReg(Arm64Lifter.RegKey(dst), new IsInstExpr(castObj, castTarget));
                        return;
                    }
                    ShapeCounters.Hit("arm64-exact-klass-cast-decline:csel-shape");
                }
                EmitCondSelect(ctx, dst, BuildFlagCompare(cond), vTrue, vFalse);
                return;
            }
            case Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW
                or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH or Arm64Mnemonic.LDURSW:
            {
                var dst = (Arm64RegisterOperand)ins.GetOperand(0);
                var size = LoadStoreSize(m, dst);
                if (ins.GetOperand(1).Kind == Arm64OperandKind.Label)
                {
                    var litVa = Arm64Lifter.BranchTarget(pc, ins, 1);
                    SetReg(Arm64Lifter.RegKey(dst), ReadGlobal(litVa, size, dst.Value.Kind >= Arm64RegisterKind.V));
                    return;
                }
                var memOp = (Arm64MemoryOperand)ins.GetOperand(1);
                var postImm = ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate ? ImmOp(ins, 2) : 0;
                var dstKey = Arm64Lifter.RegKey(dst);
                if (!IsEpilogueCalleeSaveLoad(memOp.Accessor, dst, 0))
                    SetReg(dstKey, LoadMem(ctx, memOp.Accessor, size, dst.Value.Kind >= Arm64RegisterKind.V, dst,
                        signExtend: m is Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW
                            or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH or Arm64Mnemonic.LDURSW));
                ApplyWriteback(memOp.Accessor, postImm, dstKey);
                return;
            }
            case Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW:
            {
                // Pair load (LDNP is the non-temporal spelling, LDPSW the
                // sign-extending word pair): each half is a place only on
                // its own exact proof. A pair is claimed as two places
                // only when both halves resolve; a partial pair keeps the
                // proven half and visible residue for the other, never a
                // fabricated pair value.
                var r1 = (Arm64RegisterOperand)ins.GetOperand(0);
                var r2 = (Arm64RegisterOperand)ins.GetOperand(1);
                var memOp = (Arm64MemoryOperand)ins.GetOperand(2);
                var postImm = ins.OperandCount >= 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Immediate ? ImmOp(ins, 3) : 0;
                var size = m == Arm64Mnemonic.LDPSW ? 4 : LoadStoreSize(Arm64Mnemonic.LDR, r1);
                var k1 = Arm64Lifter.RegKey(r1);
                var k2 = Arm64Lifter.RegKey(r2);
                var sign = m == Arm64Mnemonic.LDPSW;
                var firstExact = true;
                var secondExact = true;
                if (!IsEpilogueCalleeSaveLoad(memOp.Accessor, r1, 0))
                {
                    var v1 = LoadMem(ctx, memOp.Accessor, size, r1.Value.Kind >= Arm64RegisterKind.V, r1,
                        signExtend: sign, pair: true);
                    firstExact = v1 is not NativeExpr;
                    SetReg(k1, v1);
                }
                if (!IsEpilogueCalleeSaveLoad(memOp.Accessor, r2, size))
                {
                    var v2 = LoadMem(ctx, memOp.Accessor, size, r2.Value.Kind >= Arm64RegisterKind.V, r2,
                        extraDisp: size, signExtend: sign, pair: true);
                    secondExact = v2 is not NativeExpr;
                    SetReg(k2, v2);
                }
                ShapeCounters.Hit(
                    $"arm64-place-pair:load:{Arm64PlaceAccess.ClassifyPair(firstExact, secondExact)}:size{size}"
                    + $":float={(r1.Value.Kind >= Arm64RegisterKind.V ? "yes" : "no")}");
                ApplyWriteback(memOp.Accessor, postImm, k1, k2);
                return;
            }
            case Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH:
            {
                var src = (Arm64RegisterOperand)ins.GetOperand(0);
                var memOp = (Arm64MemoryOperand)ins.GetOperand(1);
                var postImm = ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate ? ImmOp(ins, 2) : 0;
                // Writeback mutation order: the store addresses through
                // the pre-instruction base plus the immediate, and only
                // then does the base move. Adjusting SP first would
                // double-count the immediate in the slot key.
                var storeSize = LoadStoreSize(m, src);
                var srcValue = GetReg(src);
                if (!IsPrologueCalleeSaveStore(memOp.Accessor, src, 0))
                    StoreMem(ctx, ins, memOp.Accessor, storeSize, srcValue);
                ApplyWriteback(memOp.Accessor, postImm);
                return;
            }
            case Arm64Mnemonic.STP or Arm64Mnemonic.STNP:
            {
                var r1 = (Arm64RegisterOperand)ins.GetOperand(0);
                var r2 = (Arm64RegisterOperand)ins.GetOperand(1);
                var memOp = (Arm64MemoryOperand)ins.GetOperand(2);
                var postImm = ins.OperandCount >= 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Immediate ? ImmOp(ins, 3) : 0;
                var size = LoadStoreSize(Arm64Mnemonic.STR, r1);
                // Both values are read before either store or the
                // writeback moves the base: a value register that is also
                // the base stores its pre-instruction value.
                var v1 = GetReg(r1);
                var v2 = GetReg(r2);
                var firstExact = true;
                var secondExact = true;
                if (!IsPrologueCalleeSaveStore(memOp.Accessor, r1, 0))
                    firstExact = StoreMem(ctx, ins, memOp.Accessor, size, v1, pair: true);
                if (!IsPrologueCalleeSaveStore(memOp.Accessor, r2, size))
                    secondExact = StoreMem(ctx, ins, memOp.Accessor, size, v2, extraDisp: size, pair: true);
                ShapeCounters.Hit(
                    $"arm64-place-pair:store:{Arm64PlaceAccess.ClassifyPair(firstExact, secondExact)}:size{size}"
                    + $":float={(r1.Value.Kind >= Arm64RegisterKind.V ? "yes" : "no")}");
                ApplyWriteback(memOp.Accessor, postImm);
                return;
            }
            case Arm64Mnemonic.BL:
            {
                _inPrologue = false;
                var target = Arm64Lifter.BranchTarget(pc, ins, 0);
                EmitCallTargetCounted(ctx, target, pc);
                SetFlagUnknown();
                return;
            }
            case Arm64Mnemonic.BLR:
            {
                _inPrologue = false;
                SetFlagUnknown();
                if (ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && TryEmitInterfaceDiamondCall(ctx, curBlock,
                        Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0))))
                    return;
                var targetExpr = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                if (TryEmitVTableCall(ctx, targetExpr, curBlock is { Predecessors.Count: > 1 }))
                    return;
                if (TryEmitDelegateCall(ctx, targetExpr))
                    return;
                if (TryEmitInvokerCall(ctx, targetExpr))
                    return;
                if (TryEmitMethodPointerCall(ctx, targetExpr))
                    return;
                if (_invokerCandidates.TryGetValue(targetExpr, out var invokerMarker))
                {
                    Counter($"arm64-invoker-call:usage={(invokerMarker.Usage is { } iu ? iu.Kind.ToString() : "none")}"
                        + $":index={(invokerMarker.Index >= 0 ? "yes" : "no")}"
                        + $":x0={ExprForm(GetRegRaw(0))}:x1={ExprForm(GetRegRaw(1))}"
                        + $":x2={ExprForm(GetRegRaw(2))}:x3={ExprForm(GetRegRaw(3))}"
                        + $":x8={ExprForm(GetRegRaw(8))}");
                    // The argument array the invoker reads: each
                    // parameter's slot form decides whether the
                    // managed call can be emitted from the array
                    // (a stored value, an address of a place, or an
                    // unbound stack slot whose content is tracked).
                    if (invokerMarker.Usage is { Kind: MetadataUsageKind.MethodRef } specUsage
                        && (uint)specUsage.Index < (uint)_sym.Registration.MethodSpecs.Count
                        && GetRegRaw(3) is StackAddrPlaceholder argsArray)
                    {
                        var specDef = _sym.Registration.MethodSpecs[specUsage.Index].MethodDefinitionIndex;
                        var specShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
                            specDef, specUsage.Index, forCallSite: true);
                        var slotForms = new List<string>();
                        for (var ai = 0; ai < specShape.Parameters.Count; ai++)
                        {
                            var pt = specShape.Parameters[ai];
                            var slot = _slots.GetValueOrDefault(argsArray.Key + ai * 8);
                            slotForms.Add($"{Expr.KindOf(pt)}/{(pt.IsValueType ? "value" : "ref")}"
                                + $":{(slot is null ? "noslot" : ExprForm(slot))}");
                        }
                        Counter($"arm64-invoker-slots:static={(specShape.IsStatic ? "yes" : "no")}"
                            + $":params{specShape.Parameters.Count}:ret={Expr.KindOf(specShape.ReturnType)}"
                            + $":slots={string.Join(";", slotForms)}");
                    }
                }
                Counter($"arm64-call:indirect:unresolved:x0{GetRegRaw(0).GetType().Name}/{GetRegRaw(0).Kind}:target={ExprForm(targetExpr)}:x1={ExprForm(GetRegRaw(1))}:v0={ExprForm(GetRegRaw(32))}");
                Unresolved++;
                ctx.IL.Add(CilOpCodes.Ldstr, $"arm64_indirect@{pc - _sym.Registration.Reader.ImageBase:X}");
                EmitFourCallNativeArgs(ctx);
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                var tmp = NewLocal(_f.Int64);
                _callNativeResultLocals.Add(tmp);
                _callNativeResultKind[tmp] =
                    $"indirect:x0={ExprForm(GetRegRaw(0))}:x1={ExprForm(GetRegRaw(1))}";
                ctx.IL.Add(CilOpCodes.Stloc, tmp);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(tmp);
                ModelFloatReturn(tmp, "indirect");
                return;
            }
            case var atomicMnemonic when Arm64PlaceAccess.ClassifyAtomic(atomicMnemonic) != Arm64AtomicForm.None:
            {
                TranslateAtomic(ctx, ins, atomicMnemonic);
                return;
            }
            case Arm64Mnemonic.PRFM or Arm64Mnemonic.HINT or Arm64Mnemonic.BTI:
                // Prefetch/hint/landing-pad instructions have no architectural effect to model.
                return;
            case Arm64Mnemonic.DMB or Arm64Mnemonic.DSB or Arm64Mnemonic.ISB or Arm64Mnemonic.CLREX:
                // Memory/exclusive-monitor barriers are ordering semantics; dropping them silently
                // would claim a weaker program than the native code. Keep them visible residue.
                Unsupported++;
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                return;
            default:
            {
                // Unsupported instruction: its destination must not keep the stale previous value.
                // Clobber every register operand to visible residue and emit a residue statement for
                // any memory or ordering effect, so later uses degrade honestly instead of flowing
                // a fabricated value into the reconstruction.
                Unsupported++;
                ShapeCounters.Hit($"arm64-unsupported:{m}");
                _notes.Add($"unsupported instruction at 0x{pc - _sym.Registration.Reader.ImageBase:X}: {ins}");
                ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                for (var oi = 0; oi < ins.OperandCount; oi++)
                {
                    if (ins.GetOperand(oi).Kind != Arm64OperandKind.Register) continue;
                    var rop = (Arm64RegisterOperand)ins.GetOperand(oi);
                    var dk = Arm64Lifter.RegKey(rop);
                    if (dk < 0 || dk == 99) continue;
                    var kind = dk >= 32 ? ValueKind.R8 : rop.Value.Kind == Arm64RegisterKind.W ? ValueKind.I4 : ValueKind.I8;
                    _regs[dk] = new NativeExpr($"unhandled:{m}", kind);
                }
                SetFlagUnknown();
                return;
            }
        }
    }

    /// <summary>
    /// The four 32-bit words a MOVI/MVNI vector immediate defines,
    /// or null for a form this proof does not cover. Byte, halfword
    /// and word lanes take the byte immediate shifted by the lane
    /// shift (inverted within the lane for MVNI, which has no byte
    /// or 64-bit form); the D forms carry the decoder-expanded
    /// 64-bit pattern, duplicated for the two-lane form and with
    /// the upper half zeroed for the scalar form. A 64-bit
    /// arrangement zeroes the upper words exactly as the native
    /// write does.
    /// </summary>
    internal static uint[]? VectorImmediateWords(
        Arm64RegisterVKind vkind, int elementCount, long imm, int shift, bool invert)
    {
        switch (vkind)
        {
            case Arm64RegisterVKind.B when !invert && shift == 0
                && elementCount is 8 or 16 && imm is >= 0 and <= 0xFF:
            {
                var word = (uint)imm * 0x01010101u;
                return elementCount == 8 ? [word, word, 0, 0] : [word, word, word, word];
            }
            case Arm64RegisterVKind.H when elementCount is 4 or 8
                && shift is 0 or 8 && imm is >= 0 and <= 0xFF:
            {
                var half = (uint)(imm << shift);
                if (invert) half = ~half & 0xFFFFu;
                var word = half | (half << 16);
                return elementCount == 4 ? [word, word, 0, 0] : [word, word, word, word];
            }
            case Arm64RegisterVKind.S when elementCount is 2 or 4
                && shift is 0 or 8 or 16 or 24 && imm is >= 0 and <= 0xFF:
            {
                var word = (uint)(imm << shift);
                if (invert) word = ~word;
                return elementCount == 2 ? [word, word, 0, 0] : [word, word, word, word];
            }
            case Arm64RegisterVKind.D when !invert && shift == 0 && elementCount == 2:
            {
                var lo = unchecked((uint)imm);
                var hi = unchecked((uint)(imm >> 32));
                return [lo, hi, lo, hi];
            }
            case Arm64RegisterVKind.D when !invert && shift == 0 && elementCount == 0:
                return [unchecked((uint)imm), unchecked((uint)(imm >> 32)), 0, 0];
            default:
                return null;
        }
    }

    /// <summary>
    /// Atomic place access. LDAR/STLR name Volatile.Read/Write and the
    /// LSE forms name Interlocked operations, but only under an exact
    /// field-address proof (see TryResolveAtomicPlace); anything else,
    /// and every exclusive load/store (whose loop is the semantics),
    /// stays visible residue with its destinations clobbered.
    /// </summary>
    private void TranslateAtomic(EmitContext ctx, in Arm64Instruction ins, Arm64Mnemonic m)
    {
        var form = Arm64PlaceAccess.ClassifyAtomic(m);
        var memIndex = ins.OperandCount - 1;
        if (ins.GetOperand(memIndex).Kind != Arm64OperandKind.Memory)
        {
            DeclineAtomic(ctx, ins, form, "operand-shape");
            return;
        }
        var memOp = (Arm64MemoryOperand)ins.GetOperand(memIndex);
        var first = (Arm64RegisterOperand)ins.GetOperand(0);
        var size = Arm64PlaceAccess.AtomicAccessSize(m, first.Value.Kind == Arm64RegisterKind.X);
        if (form == Arm64AtomicForm.ExclusiveDecline)
        {
            DeclineAtomic(ctx, ins, form, "exclusive-loop");
            return;
        }
        if (size < 4 && form != Arm64AtomicForm.VolatileRead && form != Arm64AtomicForm.VolatileWrite)
        {
            DeclineAtomic(ctx, ins, form, "narrow-no-overload");
            return;
        }
        if (TryResolveAtomicPlace(memOp.Accessor, size, out var decline) is not { } place)
        {
            DeclineAtomic(ctx, ins, form, decline);
            return;
        }
        var (address, type) = place;
        var kind = Expr.KindOf(type);
        bool Passable(Expr e) => e is ConstExpr { Value: 0 } && kind == ValueKind.Ref
            || e is not (MarkerExpr or NativeExpr) && e.Kind == kind;

        var threading = new TypeReference(ctx.Module, ctx.Module.CorLibTypeFactory.CorLibScope,
            "System.Threading", form is Arm64AtomicForm.VolatileRead or Arm64AtomicForm.VolatileWrite
                ? "Volatile" : "Interlocked");
        IMethodDescriptor Method(string name, TypeSignature ret, params TypeSignature[] args)
        {
            if (kind == ValueKind.Ref)
            {
                var parameter = new GenericParameterSignature(GenericParameterType.Method, 0);
                TypeSignature Map(TypeSignature t) => t is ByReferenceTypeSignature
                    ? new ByReferenceTypeSignature(parameter) : parameter;
                var signature = MethodSignature.CreateStatic(Map(ret), 1, args.Select(Map).ToArray());
                return new MethodSpecification(new MemberReference(threading, name, signature),
                    new GenericInstanceMethodSignature([type]));
            }
            return new MemberReference(threading, name, MethodSignature.CreateStatic(ret, args));
        }
        var byRef = new ByReferenceTypeSignature(type);

        switch (form)
        {
            case Arm64AtomicForm.VolatileRead:
            {
                address.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Call, Method("Read", type, byRef));
                var local = NewLocal(type);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                SetReg(Arm64Lifter.RegKey(first), new LocalExpr(local));
                break;
            }
            case Arm64AtomicForm.VolatileWrite:
            {
                var value = GetReg(first);
                if (!Passable(value)) { DeclineAtomic(ctx, ins, form, "value"); return; }
                address.Emit(ctx);
                Expr.EmitAs(ctx, value, type);
                ctx.IL.Add(CilOpCodes.Call, Method("Write", _f.Void, byRef, type));
                break;
            }
            case Arm64AtomicForm.CompareExchange:
            {
                var comparand = GetReg(first);
                var value = GetReg((Arm64RegisterOperand)ins.GetOperand(1));
                if (!Passable(value) || !Passable(comparand))
                {
                    DeclineAtomic(ctx, ins, form, "operand");
                    return;
                }
                address.Emit(ctx);
                Expr.EmitAs(ctx, value, type);
                Expr.EmitAs(ctx, comparand, type);
                ctx.IL.Add(CilOpCodes.Call, Method("CompareExchange", type, byRef, type, type));
                var local = NewLocal(type);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                SetReg(Arm64Lifter.RegKey(first), new LocalExpr(local));
                break;
            }
            case Arm64AtomicForm.Exchange or Arm64AtomicForm.Add:
            {
                var value = GetReg(first);
                var dst = (Arm64RegisterOperand)ins.GetOperand(1);
                if (!Passable(value) || form == Arm64AtomicForm.Add && kind == ValueKind.Ref)
                {
                    DeclineAtomic(ctx, ins, form, "operand");
                    return;
                }
                address.Emit(ctx);
                Expr.EmitAs(ctx, value, type);
                ctx.IL.Add(CilOpCodes.Call,
                    Method(form == Arm64AtomicForm.Exchange ? "Exchange" : "Add", type, byRef, type));
                var local = NewLocal(type);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                SetReg(Arm64Lifter.RegKey(dst), new LocalExpr(local));
                break;
            }
        }
        ShapeCounters.Hit($"arm64-place-atomic:{form}:size{size}:kind={kind}");
    }

    private void DeclineAtomic(EmitContext ctx, in Arm64Instruction ins, Arm64AtomicForm form, string reason)
    {
        Unsupported++;
        ShapeCounters.Hit($"arm64-place-atomic-decline:{form}:{reason}");
        ctx.IL.Add(CilOpCodes.Ldstr, ins.ToString());
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        for (var oi = 0; oi < ins.OperandCount; oi++)
        {
            if (ins.GetOperand(oi).Kind != Arm64OperandKind.Register) continue;
            var rop = (Arm64RegisterOperand)ins.GetOperand(oi);
            var dk = Arm64Lifter.RegKey(rop);
            if (dk < 0 || dk == 99) continue;
            // Only destinations are clobbered: the first operand of a
            // compare-exchange / exclusive store, the second of an
            // exchange/add, the sole operand of a load form. Source-only
            // operands keep their proven values.
            var isDestination = form switch
            {
                Arm64AtomicForm.VolatileRead or Arm64AtomicForm.CompareExchange => oi == 0,
                Arm64AtomicForm.Exchange or Arm64AtomicForm.Add => oi == 1,
                Arm64AtomicForm.ExclusiveDecline => oi == 0,
                _ => false,
            };
            if (!isDestination) continue;
            _regs[dk] = new NativeExpr($"unhandled:{ins.Mnemonic}",
                rop.Value.Kind == Arm64RegisterKind.W ? ValueKind.I4 : ValueKind.I8);
        }
        SetFlagUnknown();
    }

    private void EmitCondSelect(EmitContext ctx, in Arm64RegisterOperand dst, Expr? condExpr, Expr vTrue, Expr vFalse)
    {
        condExpr ??= new NativeExpr("arm64_cond_unknown", ValueKind.I4);
        var fallbackType = dst.Value.Kind >= Arm64RegisterKind.VScalar
            ? (dst.Value.VKind == Arm64RegisterVKind.D ? _f.Double : _f.Single)
            : (dst.Value.Kind == Arm64RegisterKind.X ? _f.Int64 : _f.Int32);
        var type = vTrue.Type ?? vFalse.Type ?? fallbackType;
        if (vTrue is StackAddrPlaceholder || vFalse is StackAddrPlaceholder)
        {
            var spArm = (StackAddrPlaceholder)(vTrue is StackAddrPlaceholder ? vTrue : vFalse);
            var otherArm = vTrue is StackAddrPlaceholder ? vFalse : vTrue;
            Counter($"arm64-stackaddr-condselect:arm={(vTrue is StackAddrPlaceholder ? "true" : "false")}"
                + $":slot={StackAddrSlotForm(spArm.Key)}"
                + $":other={otherArm.GetType().Name}/{otherArm.Kind}"
                + $":othertype={_mem.SpecialTypeCategory(otherArm.Type)}"
                + $":type={_mem.SpecialTypeCategory(type)}");
            // One arm is a stack address, the other a typed value:
            // the select's own type decides which abstraction the
            // address arm must take. A numeric select takes the
            // proven bound address; a typed select whose slot holds
            // exactly one value of the select type takes that value
            // (the shared-generic form, where both arms name the
            // storage of a value of that type and the other arm is
            // already abstracted as the value). Anything else
            // declines and stays visible residue.
            Expr ResolveArm(Expr arm)
            {
                if (arm is not StackAddrPlaceholder sp) return arm;
                if (Expr.KindOf(type) is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
                    && ResolveBoundStackAddr(ctx, arm, allowContent: false) is { } bound)
                    return bound;
                if (_slots.TryGetValue(sp.Key, out var held)
                    && held is ArgExpr or LocalExpr
                    && held.Type is { } heldType
                    && SignatureComparer.Default.Equals(heldType, type))
                {
                    Counter("arm64-stackaddr-condselect:slot-content");
                    return held;
                }
                return arm;
            }
            vTrue = ResolveArm(vTrue);
            vFalse = ResolveArm(vFalse);
        }
        if (vTrue is ConstExpr && vFalse is ConstExpr)
        {
            SetReg(Arm64Lifter.RegKey(dst), new CondSelectExpr(condExpr, vTrue, vFalse, type));
            return;
        }
        var local = NewLocal(type);
        var elseLabel = new CilInstructionLabel();
        var endLabel = new CilInstructionLabel();
        condExpr.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
        Expr.EmitAs(ctx, vTrue, type);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        ctx.IL.Add(CilOpCodes.Br, endLabel);
        elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Expr.EmitAs(ctx, vFalse, type);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        var localExpr = new LocalExpr(local);
        if (_gotValues.Contains(vTrue) || _gotValues.Contains(vFalse)
            || (vTrue is LocalExpr gl1 && _gotLocals.Contains(gl1.Local))
            || (vFalse is LocalExpr gl2 && _gotLocals.Contains(gl2.Local)))
        {
            _gotValues.Add(localExpr);
            _gotLocals.Add(local);
        }
        SetReg(Arm64Lifter.RegKey(dst), localExpr);
    }

    private void ApplyWriteback(in Arm64MemoryAccessorAny acc, long postImm, int writtenReg1 = -1, int writtenReg2 = -1)
    {
        if (acc.BaseRegister.Kind == Arm64RegisterKind.SP)
        {
            if (acc.IsPreIncrement) _spDelta -= acc.Immediate;
            else if (postImm != 0) _spDelta -= postImm;
            return;
        }
        var delta = acc.IsPreIncrement ? acc.Immediate : postImm;
        if (delta == 0 || acc.HasIndexRegister) return;
        var bk = Arm64Lifter.RawRegKey(acc.BaseRegister);
        if (bk < 0 || bk == 99 || bk == writtenReg1 || bk == writtenReg2) return;
        var baseExpr = GetRegRaw(bk);
        if (baseExpr is ConstExpr cb)
        {
            var addr = unchecked(cb.Value + delta);
            SetReg(bk, ResolveUsageAt(unchecked((ulong)addr)) ?? new ConstExpr(addr, ValueKind.I8));
            return;
        }
        if (baseExpr is StackAddrPlaceholder sp) { SetReg(bk, new StackAddrPlaceholder(sp.Key + delta)); return; }
        if (_mem.ResolveFieldAddress(baseExpr, delta) is { } fa) { SetReg(bk, fa); return; }
        // Fold the bump into an existing address sum instead of nesting
        // it: (place + offset) + delta and (place + index) + delta keep
        // the shape the next access's place proof recognises. Integer
        // address arithmetic is associative here; nothing is reordered
        // across the access itself, which already happened.
        if (baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var bl, Right: ConstExpr bc })
        {
            SetReg(bk, new BinaryExpr(CilOpCodes.Add, bl, new ConstExpr(bc.Value + delta, ValueKind.I8), ValueKind.I8));
            return;
        }
        if (baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: ConstExpr bc2, Right: var br })
        {
            SetReg(bk, new BinaryExpr(CilOpCodes.Add, new ConstExpr(bc2.Value + delta, ValueKind.I8), br, ValueKind.I8));
            return;
        }
        SetReg(bk, new BinaryExpr(CilOpCodes.Add, baseExpr, new ConstExpr(delta, ValueKind.I8), ValueKind.I8));
    }

}
