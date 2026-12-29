using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using WasmDisassembler;

namespace Il2CppStudio.Core.Lifting.Wasm;

internal sealed partial class WasmMethodEmit
{
    internal sealed class WasmV128Expr(
        Expr[] lanes,
        byte[]? rawBytes = null,
        Expr?[]? byteExprs = null,
        Expr?[]? shortExprs = null) : Expr
    {
        internal override IReadOnlyList<Expr> Children => [.. Lanes, .. (ByteExprs ?? []).OfType<Expr>(), .. (ShortExprs ?? []).OfType<Expr>()];
        public Expr[] Lanes { get; } = lanes;
        public byte[]? RawBytes { get; } = rawBytes;
        public Expr?[]? ByteExprs { get; } = byteExprs;
        public Expr?[]? ShortExprs { get; } = shortExprs;
        public override ValueKind Kind => ValueKind.Struct;
        public override void Emit(EmitContext ctx) =>
            throw new WasmUnsupportedException("v128 vector escaped without scalar lane extraction or store");
    }

    private static bool IsSimpleVector(WasmV128Expr vec)
    {
        foreach (var l in vec.Lanes)
            if (l is not (ConstExpr or FloatExpr or LocalExpr or ArgExpr or StaticFieldExpr or FieldExpr))
                return false;
        return true;
    }

    private void StoreV128ToLocals(WasmV128Expr vec, CilLocalVariable[] locs)
    {
        for (var k = 0; k < 4; k++)
        {
            var target = locs[k].VariableType;
            var e = target.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4
                ? AsFloatLane(vec, k)
                : AsIntLane(vec, k);
            Expr.EmitAs(ctx, e, target);
            ctx.IL.Add(CilOpCodes.Stloc, locs[k]);
        }
    }

    private void EmitSimdSelect(Expr cond, WValue v1, WValue v2)
    {
        var a = AsV128(v1);
        var b = AsV128(v2);
        var resLocals = new CilLocalVariable[4];
        for (var k = 0; k < 4; k++)
        {
            var isFloat = a.Lanes[k].Kind == ValueKind.R4 && b.Lanes[k].Kind == ValueKind.R4;
            resLocals[k] = NewLocal(isFloat ? _f.Single : _f.Int32);
        }
        var elseLabel = new CilInstructionLabel();
        var endLabel = new CilInstructionLabel();
        Expr.EmitAs(ctx, cond, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
        StoreV128ToLocals(a, resLocals);
        ctx.IL.Add(CilOpCodes.Br, endLabel);
        elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        StoreV128ToLocals(b, resLocals);
        endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Push(new WasmV128Expr([new LocalExpr(resLocals[0]), new LocalExpr(resLocals[1]), new LocalExpr(resLocals[2]), new LocalExpr(resLocals[3])]), TV128);
    }

    private void EmitSimdInstruction(WasmInstruction ins)
    {
        switch (ins.Mnemonic)
        {
            // Vector constant & memory loads/stores
            case WasmMnemonic.V128Const:
            {
                var bytes = (byte[])ins.Operands[0];
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                    lanes[k] = new ConstExpr(BitConverter.ToInt32(bytes, k * 4), ValueKind.I4, fromFloatBits: true);
                Push(new WasmV128Expr(lanes, bytes), TV128);
                return;
            }
            case WasmMnemonic.V128Load:
                EmitV128LoadFull((int)Convert.ToUInt32(ins.Operands[1]));
                return;
            case WasmMnemonic.V128Load64Zero:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var l0 = LoadV128Lane4(addr, off);
                var l1 = LoadV128Lane4(addr, off + 4);
                Push(new WasmV128Expr([l0, l1, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4)]), TV128);
                return;
            }
            case WasmMnemonic.V128Load32Zero:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var (lane0, byteExprs) = LoadV128Bytes4(addr, off);
                if (byteExprs is not null)
                {
                    var fullBytes = new Expr?[16];
                    for (var b = 0; b < 4; b++) fullBytes[b] = byteExprs[b];
                    for (var b = 4; b < 16; b++) fullBytes[b] = new ConstExpr(0, ValueKind.I4);
                    Push(new WasmV128Expr([lane0, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4)], byteExprs: fullBytes), TV128);
                }
                else
                {
                    Push(new WasmV128Expr([lane0, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4)]), TV128);
                }
                return;
            }
            case WasmMnemonic.V128Load8Splat:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var b = SpillIfImpure(LoadFrom(addr, 1, off) ?? new NativeExpr($"*(u8*)({addr.Expr.Describe()}+0x{addr.Disp + off:X})", ValueKind.I4), _f.Byte);
                var byteExprs = new Expr?[16];
                Array.Fill(byteExprs, b);
                Push(new WasmV128Expr([b, b, b, b], byteExprs: byteExprs), TV128);
                return;
            }
            case WasmMnemonic.V128Load16Splat:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var s = SpillIfImpure(LoadFrom(addr, 2, off) ?? new NativeExpr($"*(u16*)({addr.Expr.Describe()}+0x{addr.Disp + off:X})", ValueKind.I4), _f.UInt16);
                var shortExprs = new Expr?[8];
                Array.Fill(shortExprs, s);
                Push(new WasmV128Expr([s, s, s, s], shortExprs: shortExprs), TV128);
                return;
            }
            case WasmMnemonic.V128Load32Splat:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var v = SpillIfImpure(LoadV128Lane4(addr, off), _f.Int32);
                Push(new WasmV128Expr([v, v, v, v]), TV128);
                return;
            }
            case WasmMnemonic.V128Load64Splat:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                var l0 = SpillIfImpure(LoadV128Lane4(addr, off), _f.Int32);
                var l1 = SpillIfImpure(LoadV128Lane4(addr, off + 4), _f.Int32);
                Push(new WasmV128Expr([l0, l1, l0, l1]), TV128);
                return;
            }
            case WasmMnemonic.V128Load8Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 15;
                var vec = AsV128(Pop());
                var addr = Pop();
                var b = LoadFrom(addr, 1, off) ?? new NativeExpr($"*(u8*)({addr.Expr.Describe()}+0x{addr.Disp + off:X})", ValueKind.I4);
                Push(ReplaceByteLane(vec, lane, b), TV128);
                return;
            }
            case WasmMnemonic.V128Load16Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 7;
                var vec = AsV128(Pop());
                var addr = Pop();
                var s = LoadFrom(addr, 2, off) ?? new NativeExpr($"*(u16*)({addr.Expr.Describe()}+0x{addr.Disp + off:X})", ValueKind.I4);
                Push(ReplaceShortLane(vec, lane, s), TV128);
                return;
            }
            case WasmMnemonic.V128Load32Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 3;
                var vec = AsV128(Pop());
                var addr = Pop();
                var v = LoadV128Lane4(addr, off);
                var lanes = (Expr[])vec.Lanes.Clone();
                lanes[lane] = v;
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.V128Load64Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 1;
                var vec = AsV128(Pop());
                var addr = Pop();
                var lanes = (Expr[])vec.Lanes.Clone();
                lanes[lane * 2] = LoadV128Lane4(addr, off);
                lanes[lane * 2 + 1] = LoadV128Lane4(addr, off + 4);
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.V128Load8x8S:
            case WasmMnemonic.V128Load8x8U:
            case WasmMnemonic.V128Load16x4S:
            case WasmMnemonic.V128Load16x4U:
            case WasmMnemonic.V128Load32x2S:
            case WasmMnemonic.V128Load32x2U:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var addr = Pop();
                if (ins.Mnemonic is WasmMnemonic.V128Load32x2S or WasmMnemonic.V128Load32x2U)
                {
                    var signed = ins.Mnemonic == WasmMnemonic.V128Load32x2S;
                    var a0 = new ConvExpr(LoadV128Lane4(addr, off), signed ? _f.Int64 : _f.UInt64);
                    var a1 = new ConvExpr(LoadV128Lane4(addr, off + 4), signed ? _f.Int64 : _f.UInt64);
                    Push(new WasmV128Expr([a0, new ConstExpr(0, ValueKind.I4), a1, new ConstExpr(0, ValueKind.I4)]), TV128);
                }
                else
                {
                    var l0 = LoadV128Lane4(addr, off);
                    var l1 = LoadV128Lane4(addr, off + 4);
                    Push(new WasmV128Expr([l0, l1, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4)]), TV128);
                }
                return;
            }
            case WasmMnemonic.V128Store:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var vec = AsV128(Pop());
                var addr = Pop();
                StoreV128ToMemory(addr, off, vec);
                return;
            }
            case WasmMnemonic.V128Store8Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 15;
                var vec = AsV128(Pop());
                var addr = Pop();
                if (addr.Expr is not ConstExpr) StoreTo(addr.WithDisp(off), 1, new WValue(GetByteLane(vec, lane), TI32));
                return;
            }
            case WasmMnemonic.V128Store16Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 7;
                var vec = AsV128(Pop());
                var addr = Pop();
                if (addr.Expr is not ConstExpr) StoreTo(addr.WithDisp(off), 2, new WValue(GetShortLane(vec, lane), TI32));
                return;
            }
            case WasmMnemonic.V128Store32Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 3;
                var vec = AsV128(Pop());
                var addr = Pop();
                if (addr.Expr is not ConstExpr) StoreTo(addr.WithDisp(off), 4, new WValue(vec.Lanes[lane], vec.Lanes[lane].Kind == ValueKind.R4 ? TF32 : TI32));
                return;
            }
            case WasmMnemonic.V128Store64Lane:
            {
                var off = (int)Convert.ToUInt32(ins.Operands[1]);
                var lane = (int)Convert.ToUInt32(ins.Operands[2]) & 1;
                var vec = AsV128(Pop());
                var addr = Pop();
                if (addr.Expr is not ConstExpr)
                {
                    var lo = vec.Lanes[lane * 2];
                    var hi = vec.Lanes[lane * 2 + 1];
                    _ = StoreTo(addr.WithDisp(off), 4, new WValue(lo, lo.Kind == ValueKind.R4 ? TF32 : TI32));
                    _ = StoreTo(addr.WithDisp(off + 4), 4, new WValue(hi, hi.Kind == ValueKind.R4 ? TF32 : TI32));
                }
                return;
            }

            // Shuffle / Swizzle
            case WasmMnemonic.I8x16Shuffle:
                EmitI8x16Shuffle((byte[])ins.Operands[0]);
                return;
            case WasmMnemonic.I8x16Swizzle:
            {
                var idx = AsV128(Pop());
                var src = AsV128(Pop());
                if (src.RawBytes is { } sb && idx.RawBytes is { } ib)
                {
                    var outBytes = new byte[16];
                    var lanes = new Expr[4];
                    for (var k = 0; k < 16; k++) outBytes[k] = ib[k] < 16 ? sb[ib[k]] : (byte)0;
                    for (var k = 0; k < 4; k++) lanes[k] = new ConstExpr(BitConverter.ToInt32(outBytes, k * 4), ValueKind.I4, fromFloatBits: true);
                    Push(new WasmV128Expr(lanes, outBytes), TV128);
                }
                else
                {
                    Push(NativeV128("i8x16.swizzle"), TV128);
                }
                return;
            }

            // Splats
            case WasmMnemonic.F32x4Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.R4), _f.Single);
                Push(new WasmV128Expr([v, v, v, v]), TV128);
                return;
            }
            case WasmMnemonic.I32x4Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.I4), _f.Int32);
                Push(new WasmV128Expr([v, v, v, v]), TV128);
                return;
            }
            case WasmMnemonic.I16x8Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.I4), _f.Int32);
                var s = new Expr?[8];
                Array.Fill(s, v);
                var rep = new BinaryExpr(CilOpCodes.Or,
                    new BinaryExpr(CilOpCodes.And, v, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4),
                    new BinaryExpr(CilOpCodes.Shl, v, new ConstExpr(16, ValueKind.I4), ValueKind.I4), ValueKind.I4);
                var packed = SpillIfImpure(rep, _f.Int32);
                Push(new WasmV128Expr([packed, packed, packed, packed], shortExprs: s), TV128);
                return;
            }
            case WasmMnemonic.I8x16Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.I4), _f.Int32);
                var b = new Expr?[16];
                Array.Fill(b, v);
                var packed = v is ConstExpr c
                    ? (Expr)new ConstExpr(unchecked((int)((uint)(c.Value & 0xFF) * 0x01010101u)), ValueKind.I4)
                    : new BinaryExpr(CilOpCodes.Mul, new BinaryExpr(CilOpCodes.And, v, new ConstExpr(0xFF, ValueKind.I4), ValueKind.I4), new ConstExpr(0x01010101, ValueKind.I4), ValueKind.I4);
                Push(new WasmV128Expr([packed, packed, packed, packed], byteExprs: b), TV128);
                return;
            }
            case WasmMnemonic.I64x2Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.I8), _f.Int64);
                Expr lo, hi;
                if (v is ConstExpr c)
                {
                    lo = new ConstExpr(unchecked((int)(c.Value & 0xFFFFFFFFL)), ValueKind.I4);
                    hi = new ConstExpr(unchecked((int)((ulong)c.Value >> 32)), ValueKind.I4);
                }
                else
                {
                    lo = new ConvExpr(v, _f.Int32);
                    hi = new ConvExpr(new ShiftExpr(CilOpCodes.Shr_Un, v, new ConstExpr(32, ValueKind.I4), true), _f.Int32);
                }
                Push(new WasmV128Expr([lo, hi, lo, hi]), TV128);
                return;
            }
            case WasmMnemonic.F64x2Splat:
            {
                var v = SpillIfImpure(As(Pop(), ValueKind.R8), _f.Double);
                if (v is FloatExpr fl)
                {
                    var bits = BitConverter.DoubleToInt64Bits(fl.Value);
                    var raw = new byte[16];
                    Buffer.BlockCopy(BitConverter.GetBytes(bits), 0, raw, 0, 8);
                    Buffer.BlockCopy(BitConverter.GetBytes(bits), 0, raw, 8, 8);
                    var lo = new ConstExpr(unchecked((int)bits), ValueKind.I4, true);
                    var hi = new ConstExpr(unchecked((int)(bits >> 32)), ValueKind.I4, true);
                    Push(new WasmV128Expr([lo, hi, lo, hi], raw), TV128);
                }
                else
                {
                    Push(new WasmV128Expr([v, new ConstExpr(0, ValueKind.I4), v, new ConstExpr(0, ValueKind.I4)]), TV128);
                }
                return;
            }

            // Lane extract / replace
            case WasmMnemonic.F32x4ExtractLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 3;
                Push(AsFloatLane(AsV128(Pop()), lane), TF32);
                return;
            }
            case WasmMnemonic.F32x4ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 3;
                var val = Pop();
                var vec = AsV128(Pop());
                var lanes = (Expr[])vec.Lanes.Clone();
                lanes[lane] = As(val, ValueKind.R4);
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.I32x4ExtractLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 3;
                Push(AsIntLane(AsV128(Pop()), lane), TI32);
                return;
            }
            case WasmMnemonic.I32x4ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 3;
                var val = Pop();
                var vec = AsV128(Pop());
                var lanes = (Expr[])vec.Lanes.Clone();
                lanes[lane] = As(val, ValueKind.I4);
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.I8x16ExtractLaneS:
            case WasmMnemonic.I8x16ExtractLaneU:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 15;
                var b = GetByteLane(AsV128(Pop()), lane);
                if (ins.Mnemonic == WasmMnemonic.I8x16ExtractLaneS)
                    b = b is ConstExpr c ? new ConstExpr(unchecked((sbyte)c.Value), ValueKind.I4) : new SignExtendExpr(b, CilOpCodes.Conv_I1, ValueKind.I4);
                Push(b, TI32);
                return;
            }
            case WasmMnemonic.I8x16ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 15;
                var val = Pop();
                var vec = AsV128(Pop());
                Push(ReplaceByteLane(vec, lane, As(val, ValueKind.I4)), TV128);
                return;
            }
            case WasmMnemonic.I16x8ExtractLaneS:
            case WasmMnemonic.I16x8ExtractLaneU:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 7;
                var s = GetShortLane(AsV128(Pop()), lane);
                if (ins.Mnemonic == WasmMnemonic.I16x8ExtractLaneS)
                    s = s is ConstExpr c ? new ConstExpr(unchecked((short)c.Value), ValueKind.I4) : new SignExtendExpr(s, CilOpCodes.Conv_I2, ValueKind.I4);
                Push(s, TI32);
                return;
            }
            case WasmMnemonic.I16x8ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 7;
                var val = Pop();
                var vec = AsV128(Pop());
                Push(ReplaceShortLane(vec, lane, As(val, ValueKind.I4)), TV128);
                return;
            }
            case WasmMnemonic.I64x2ExtractLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 1;
                Push(AsInt64Lane(AsV128(Pop()), lane), TI64);
                return;
            }
            case WasmMnemonic.I64x2ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 1;
                var val = As(Pop(), ValueKind.I8);
                var vec = AsV128(Pop());
                var lanes = (Expr[])vec.Lanes.Clone();
                lanes[lane * 2] = new ConvExpr(val, _f.Int32);
                lanes[lane * 2 + 1] = new ConvExpr(new ShiftExpr(CilOpCodes.Shr_Un, val, new ConstExpr(32, ValueKind.I4), true), _f.Int32);
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.F64x2ExtractLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 1;
                Push(AsDoubleLane(AsV128(Pop()), lane), TF64);
                return;
            }
            case WasmMnemonic.F64x2ReplaceLane:
            {
                var lane = (int)Convert.ToUInt32(ins.Operands[0]) & 1;
                var val = As(Pop(), ValueKind.R8);
                var vec = AsV128(Pop());
                var lanes = (Expr[])vec.Lanes.Clone();
                if (val is FloatExpr fl)
                {
                    var bits = BitConverter.DoubleToInt64Bits(fl.Value);
                    lanes[lane * 2] = new ConstExpr(unchecked((int)bits), ValueKind.I4, true);
                    lanes[lane * 2 + 1] = new ConstExpr(unchecked((int)(bits >> 32)), ValueKind.I4, true);
                }
                else
                {
                    lanes[lane * 2] = val;
                    lanes[lane * 2 + 1] = new ConstExpr(0, ValueKind.I4);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }

            // f32x4 unary & binary
            case WasmMnemonic.F32x4Add: EmitF32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Add, a, b, ValueKind.R4)); return;
            case WasmMnemonic.F32x4Sub: EmitF32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Sub, a, b, ValueKind.R4)); return;
            case WasmMnemonic.F32x4Mul: EmitF32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Mul, a, b, ValueKind.R4)); return;
            case WasmMnemonic.F32x4Div: EmitF32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Div, a, b, ValueKind.R4)); return;
            case WasmMnemonic.F32x4Min or WasmMnemonic.F32x4PMin: EmitF32x4Binary((a, b) => new MathCallExpr("Min", _f.Single, a, b)); return;
            case WasmMnemonic.F32x4Max or WasmMnemonic.F32x4PMax: EmitF32x4Binary((a, b) => new MathCallExpr("Max", _f.Single, a, b)); return;
            case WasmMnemonic.F32x4Neg: EmitF32x4Unary(a => new UnaryExpr(CilOpCodes.Neg, a)); return;
            case WasmMnemonic.F32x4Abs: EmitF32x4Unary(a => new MathCallExpr("Abs", _f.Single, a)); return;
            case WasmMnemonic.F32x4Sqrt: EmitF32x4Unary(a => new ConvExpr(new MathCallExpr("Sqrt", _f.Double, new ConvExpr(a, _f.Double)), _f.Single)); return;
            case WasmMnemonic.F32x4Ceil: EmitF32x4Unary(a => new ConvExpr(new MathCallExpr("Ceiling", _f.Double, new ConvExpr(a, _f.Double)), _f.Single)); return;
            case WasmMnemonic.F32x4Floor: EmitF32x4Unary(a => new ConvExpr(new MathCallExpr("Floor", _f.Double, new ConvExpr(a, _f.Double)), _f.Single)); return;
            case WasmMnemonic.F32x4Trunc: EmitF32x4Unary(a => new ConvExpr(new MathCallExpr("Truncate", _f.Double, new ConvExpr(a, _f.Double)), _f.Single)); return;
            case WasmMnemonic.F32x4Nearest: EmitF32x4Unary(a => new ConvExpr(new MathCallExpr("Round", _f.Double, new ConvExpr(a, _f.Double)), _f.Single)); return;
            case WasmMnemonic.F32x4Eq: EmitF32x4Compare(Condition.Eq); return;
            case WasmMnemonic.F32x4Ne: EmitF32x4Compare(Condition.Ne); return;
            case WasmMnemonic.F32x4Lt: EmitF32x4Compare(Condition.Lt); return;
            case WasmMnemonic.F32x4Gt: EmitF32x4Compare(Condition.Gt); return;
            case WasmMnemonic.F32x4Le: EmitF32x4Compare(Condition.Le); return;
            case WasmMnemonic.F32x4Ge: EmitF32x4Compare(Condition.Ge); return;

            // f64x2 unary & binary
            case WasmMnemonic.F64x2Add: EmitF64x2Binary((a, b) => new BinaryExpr(CilOpCodes.Add, a, b, ValueKind.R8)); return;
            case WasmMnemonic.F64x2Sub: EmitF64x2Binary((a, b) => new BinaryExpr(CilOpCodes.Sub, a, b, ValueKind.R8)); return;
            case WasmMnemonic.F64x2Mul: EmitF64x2Binary((a, b) => new BinaryExpr(CilOpCodes.Mul, a, b, ValueKind.R8)); return;
            case WasmMnemonic.F64x2Div: EmitF64x2Binary((a, b) => new BinaryExpr(CilOpCodes.Div, a, b, ValueKind.R8)); return;
            case WasmMnemonic.F64x2Min or WasmMnemonic.F64x2PMin: EmitF64x2Binary((a, b) => new MathCallExpr("Min", _f.Double, a, b)); return;
            case WasmMnemonic.F64x2Max or WasmMnemonic.F64x2PMax: EmitF64x2Binary((a, b) => new MathCallExpr("Max", _f.Double, a, b)); return;
            case WasmMnemonic.F64x2Neg: EmitF64x2Unary(a => new UnaryExpr(CilOpCodes.Neg, a)); return;
            case WasmMnemonic.F64x2Abs: EmitF64x2Unary(a => new MathCallExpr("Abs", _f.Double, a)); return;
            case WasmMnemonic.F64x2Sqrt: EmitF64x2Unary(a => new MathCallExpr("Sqrt", _f.Double, a)); return;
            case WasmMnemonic.F64x2Ceil: EmitF64x2Unary(a => new MathCallExpr("Ceiling", _f.Double, a)); return;
            case WasmMnemonic.F64x2Floor: EmitF64x2Unary(a => new MathCallExpr("Floor", _f.Double, a)); return;
            case WasmMnemonic.F64x2Trunc: EmitF64x2Unary(a => new MathCallExpr("Truncate", _f.Double, a)); return;
            case WasmMnemonic.F64x2Nearest: EmitF64x2Unary(a => new MathCallExpr("Round", _f.Double, a)); return;

            // Widening & int <-> float conversions (including Color32 -> Color pipeline)
            case WasmMnemonic.I16x8ExtendLowI8x16U or WasmMnemonic.I16x8ExtendLowI8x16S:
            case WasmMnemonic.I16x8ExtendHighI8x16U or WasmMnemonic.I16x8ExtendHighI8x16S:
            {
                var vec = AsV128(Pop());
                var high = ins.Mnemonic is WasmMnemonic.I16x8ExtendHighI8x16U or WasmMnemonic.I16x8ExtendHighI8x16S;
                var signed = ins.Mnemonic is WasmMnemonic.I16x8ExtendLowI8x16S or WasmMnemonic.I16x8ExtendHighI8x16S;
                var baseIdx = high ? 8 : 0;
                var shorts = new Expr?[8];
                for (var s = 0; s < 8; s++)
                {
                    var b = GetByteLane(vec, baseIdx + s);
                    shorts[s] = signed && b is not ConstExpr ? new SignExtendExpr(b, CilOpCodes.Conv_I1, ValueKind.I4)
                        : signed && b is ConstExpr c ? new ConstExpr(unchecked((sbyte)c.Value), ValueKind.I4)
                        : b;
                }
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++) lanes[k] = Pack2Shorts(shorts[k * 2]!, shorts[k * 2 + 1]!);
                Push(new WasmV128Expr(lanes, shortExprs: shorts), TV128);
                return;
            }
            case WasmMnemonic.I32x4ExtendLowI16x8U or WasmMnemonic.I32x4ExtendLowI16x8S:
            case WasmMnemonic.I32x4ExtendHighI16x8U or WasmMnemonic.I32x4ExtendHighI16x8S:
            {
                var vec = AsV128(Pop());
                var high = ins.Mnemonic is WasmMnemonic.I32x4ExtendHighI16x8U or WasmMnemonic.I32x4ExtendHighI16x8S;
                var signed = ins.Mnemonic is WasmMnemonic.I32x4ExtendLowI16x8S or WasmMnemonic.I32x4ExtendHighI16x8S;
                var baseIdx = high ? 4 : 0;
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    var s = GetShortLane(vec, baseIdx + k);
                    lanes[k] = signed && s is not ConstExpr ? new SignExtendExpr(s, CilOpCodes.Conv_I2, ValueKind.I4)
                        : signed && s is ConstExpr c ? new ConstExpr(unchecked((short)c.Value), ValueKind.I4)
                        : s;
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.I64x2ExtendLowI32x4S or WasmMnemonic.I64x2ExtendLowI32x4U:
            case WasmMnemonic.I64x2ExtendHighI32x4S or WasmMnemonic.I64x2ExtendHighI32x4U:
            {
                var vec = AsV128(Pop());
                var high = ins.Mnemonic is WasmMnemonic.I64x2ExtendHighI32x4S or WasmMnemonic.I64x2ExtendHighI32x4U;
                var signed = ins.Mnemonic is WasmMnemonic.I64x2ExtendLowI32x4S or WasmMnemonic.I64x2ExtendHighI32x4S;
                var b = high ? 2 : 0;
                var l0 = AsIntLane(vec, b);
                var l1 = AsIntLane(vec, b + 1);
                Push(new WasmV128Expr([
                    new ConvExpr(l0, signed ? _f.Int64 : _f.UInt64),
                    new ConstExpr(0, ValueKind.I4),
                    new ConvExpr(l1, signed ? _f.Int64 : _f.UInt64),
                    new ConstExpr(0, ValueKind.I4)]), TV128);
                return;
            }
            case WasmMnemonic.F32x4ConvertI32x4S or WasmMnemonic.F32x4ConvertI32x4U:
            {
                var vec = AsV128(Pop());
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    var iv = AsIntLane(vec, k);
                    lanes[k] = iv is ConstExpr c
                        ? new FloatExpr(ins.Mnemonic == WasmMnemonic.F32x4ConvertI32x4U ? (float)unchecked((uint)c.Value) : (float)unchecked((int)c.Value), single: true)
                        : new ConvExpr(iv, _f.Single);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.I32x4TruncSatF32x4S or WasmMnemonic.I32x4TruncSatF32x4U:
            {
                var vec = AsV128(Pop());
                var t = ins.Mnemonic == WasmMnemonic.I32x4TruncSatF32x4U ? _f.UInt32 : _f.Int32;
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    var fv = AsFloatLane(vec, k);
                    lanes[k] = new ConvExpr(fv, t);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.F64x2PromoteLowF32x4:
            {
                var vec = AsV128(Pop());
                var f0 = new ConvExpr(AsFloatLane(vec, 0), _f.Double);
                var f1 = new ConvExpr(AsFloatLane(vec, 1), _f.Double);
                Push(new WasmV128Expr([f0, new ConstExpr(0, ValueKind.I4), f1, new ConstExpr(0, ValueKind.I4)]), TV128);
                return;
            }
            case WasmMnemonic.F32x4DemoteF64x2Zero:
            {
                var vec = AsV128(Pop());
                var d0 = new ConvExpr(AsDoubleLane(vec, 0), _f.Single);
                var d1 = new ConvExpr(AsDoubleLane(vec, 1), _f.Single);
                Push(new WasmV128Expr([d0, d1, new FloatExpr(0f, true), new FloatExpr(0f, true)]), TV128);
                return;
            }

            // Bitwise & v128 masks
            case WasmMnemonic.V128Not:
                EmitI32x4Unary(a => new UnaryExpr(CilOpCodes.Not, a));
                return;
            case WasmMnemonic.V128And:
            {
                var b = AsV128(Pop());
                var a = AsV128(Pop());
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    if (b.Lanes[k] is ConstExpr bc && unchecked((uint)bc.Value) == 0x7FFF_FFFFu)
                        lanes[k] = new MathCallExpr("Abs", _f.Single, AsFloatLane(a, k));
                    else if (a.Lanes[k] is ConstExpr ac && unchecked((uint)ac.Value) == 0x7FFF_FFFFu)
                        lanes[k] = new MathCallExpr("Abs", _f.Single, AsFloatLane(b, k));
                    else
                        lanes[k] = new BinaryExpr(CilOpCodes.And, AsIntLane(a, k), AsIntLane(b, k), ValueKind.I4);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.V128AndNot:
                EmitI32x4Binary((a, b) => new BinaryExpr(CilOpCodes.And, a, new UnaryExpr(CilOpCodes.Not, b), ValueKind.I4));
                return;
            case WasmMnemonic.V128Or:
                EmitI32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Or, a, b, ValueKind.I4));
                return;
            case WasmMnemonic.V128Xor:
            {
                var b = AsV128(Pop());
                var a = AsV128(Pop());
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    if (b.Lanes[k] is ConstExpr bc && unchecked((uint)bc.Value) == 0x8000_0000u)
                        lanes[k] = new UnaryExpr(CilOpCodes.Neg, AsFloatLane(a, k));
                    else if (a.Lanes[k] is ConstExpr ac && unchecked((uint)ac.Value) == 0x8000_0000u)
                        lanes[k] = new UnaryExpr(CilOpCodes.Neg, AsFloatLane(b, k));
                    else
                        lanes[k] = new BinaryExpr(CilOpCodes.Xor, AsIntLane(a, k), AsIntLane(b, k), ValueKind.I4);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.V128BitSelect:
            {
                var mask = AsV128(Pop());
                var v2 = AsV128(Pop());
                var v1 = AsV128(Pop());
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    var isFloat = v1.Lanes[k].Kind == ValueKind.R4 || v2.Lanes[k].Kind == ValueKind.R4;
                    if (mask.Lanes[k] is ConstExpr mc)
                        lanes[k] = mc.Value == 0 ? v2.Lanes[k] : unchecked((uint)mc.Value) == uint.MaxValue ? v1.Lanes[k] : new CondSelectExpr(new CompareExpr(Condition.Ne, AsIntLane(mask, k), new ConstExpr(0, ValueKind.I4)), v1.Lanes[k], v2.Lanes[k], isFloat ? _f.Single : _f.Int32);
                    else
                        lanes[k] = new CondSelectExpr(new CompareExpr(Condition.Ne, AsIntLane(mask, k), new ConstExpr(0, ValueKind.I4)), isFloat ? AsFloatLane(v1, k) : AsIntLane(v1, k), isFloat ? AsFloatLane(v2, k) : AsIntLane(v2, k), isFloat ? _f.Single : _f.Int32);
                }
                Push(new WasmV128Expr(lanes), TV128);
                return;
            }
            case WasmMnemonic.V128AnyTrue:
            {
                var vec = AsV128(Pop());
                Expr any = new CompareExpr(Condition.Ne, AsIntLane(vec, 0), new ConstExpr(0, ValueKind.I4));
                for (var k = 1; k < 4; k++)
                    any = new BinaryExpr(CilOpCodes.Or, any, new CompareExpr(Condition.Ne, AsIntLane(vec, k), new ConstExpr(0, ValueKind.I4)), ValueKind.I4);
                Push(any, TI32);
                return;
            }

            // Integer i32x4 elementwise
            case WasmMnemonic.I32x4Add: EmitI32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Add, a, b, ValueKind.I4)); return;
            case WasmMnemonic.I32x4Sub: EmitI32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Sub, a, b, ValueKind.I4)); return;
            case WasmMnemonic.I32x4Mul: EmitI32x4Binary((a, b) => new BinaryExpr(CilOpCodes.Mul, a, b, ValueKind.I4)); return;
            case WasmMnemonic.I32x4Neg: EmitI32x4Unary(a => new UnaryExpr(CilOpCodes.Neg, a)); return;
            case WasmMnemonic.I32x4Abs: EmitI32x4Unary(a => new MathCallExpr("Abs", _f.Int32, a)); return;
            case WasmMnemonic.I32x4Shl: EmitI32x4Shift(CilOpCodes.Shl); return;
            case WasmMnemonic.I32x4ShrS: EmitI32x4Shift(CilOpCodes.Shr); return;
            case WasmMnemonic.I32x4ShrU: EmitI32x4Shift(CilOpCodes.Shr_Un); return;
            case WasmMnemonic.I32x4Eq: EmitI32x4Compare(Condition.Eq); return;
            case WasmMnemonic.I32x4Ne: EmitI32x4Compare(Condition.Ne); return;
            case WasmMnemonic.I32x4LtS: EmitI32x4Compare(Condition.Lt); return;
            case WasmMnemonic.I32x4LtU: EmitI32x4Compare(Condition.LtUn); return;
            case WasmMnemonic.I32x4GtS: EmitI32x4Compare(Condition.Gt); return;
            case WasmMnemonic.I32x4GtU: EmitI32x4Compare(Condition.GtUn); return;
            case WasmMnemonic.I32x4LeS: EmitI32x4Compare(Condition.Le); return;
            case WasmMnemonic.I32x4LeU: EmitI32x4Compare(Condition.LeUn); return;
            case WasmMnemonic.I32x4GeS: EmitI32x4Compare(Condition.Ge); return;
            case WasmMnemonic.I32x4GeU: EmitI32x4Compare(Condition.GeUn); return;

            case WasmMnemonic.I32x4AllTrue or WasmMnemonic.I16x8AllTrue or WasmMnemonic.I8x16AllTrue or WasmMnemonic.I64x2AllTrue:
            {
                var vec = AsV128(Pop());
                Expr all = new CompareExpr(Condition.Ne, AsIntLane(vec, 0), new ConstExpr(0, ValueKind.I4));
                for (var k = 1; k < 4; k++)
                    all = new BinaryExpr(CilOpCodes.And, all, new CompareExpr(Condition.Ne, AsIntLane(vec, k), new ConstExpr(0, ValueKind.I4)), ValueKind.I4);
                Push(all, TI32);
                return;
            }
            case WasmMnemonic.I8x16Bitmask or WasmMnemonic.I16x8Bitmask or WasmMnemonic.I32x4Bitmask or WasmMnemonic.I64x2Bitmask:
            {
                _ = Pop();
                Push(new NativeExpr(ins.Mnemonic.ToString().ToLowerInvariant(), ValueKind.I4), TI32);
                return;
            }

            // Catch-all for any remaining valid 0xFD SIMD / Relaxed SIMD instructions: preserve stack arity
            default:
                EmitFallbackSimd(ins.Mnemonic);
                return;
        }
    }

    private void EmitFallbackSimd(WasmMnemonic m)
    {
        var label = m.ToString().ToLowerInvariant();
        if (m is WasmMnemonic.I8x16Shl or WasmMnemonic.I8x16ShrS or WasmMnemonic.I8x16ShrU
            or WasmMnemonic.I16x8Shl or WasmMnemonic.I16x8ShrS or WasmMnemonic.I16x8ShrU
            or WasmMnemonic.I64x2Shl or WasmMnemonic.I64x2ShrS or WasmMnemonic.I64x2ShrU)
        {
            _ = Pop();
            _ = Pop();
            Push(NativeV128(label), TV128);
            return;
        }
        if (m is WasmMnemonic.I8x16Abs or WasmMnemonic.I8x16Neg or WasmMnemonic.I8x16Popcnt
            or WasmMnemonic.I16x8Abs or WasmMnemonic.I16x8Neg
            or WasmMnemonic.I16x8ExtAddPairwiseI8x16S or WasmMnemonic.I16x8ExtAddPairwiseI8x16U
            or WasmMnemonic.I32x4ExtAddPairwiseI16x8S or WasmMnemonic.I32x4ExtAddPairwiseI16x8U
            or WasmMnemonic.I64x2Abs or WasmMnemonic.I64x2Neg
            or WasmMnemonic.I32x4TruncSatF64x2SZero or WasmMnemonic.I32x4TruncSatF64x2UZero
            or WasmMnemonic.F64x2ConvertLowI32x4S or WasmMnemonic.F64x2ConvertLowI32x4U)
        {
            _ = Pop();
            Push(NativeV128(label), TV128);
            return;
        }
        _ = Pop();
        _ = Pop();
        Push(NativeV128(label), TV128);
    }

    private static WasmV128Expr NativeV128(string name) =>
        new([new NativeExpr($"{name}_0", ValueKind.I4), new NativeExpr($"{name}_1", ValueKind.I4), new NativeExpr($"{name}_2", ValueKind.I4), new NativeExpr($"{name}_3", ValueKind.I4)]);

    private void EmitV128LoadFull(int offset)
    {
        var addr = Pop();
        if (addr.Expr is ConstExpr c && owner is not null)
        {
            var targetVa = unchecked((uint)(c.Value + addr.Disp + offset));
            var reader = owner.Symbolizer.Registration.Reader;
            if (!reader.IsWritableData(targetVa) && reader.IsMapped(targetVa))
            {
                var raw = new byte[16];
                var lanes = new Expr[4];
                for (var k = 0; k < 4; k++)
                {
                    var bits = reader.ReadI32(targetVa + (uint)(k * 4));
                    Buffer.BlockCopy(BitConverter.GetBytes(bits), 0, raw, k * 4, 4);
                    lanes[k] = new ConstExpr(bits, ValueKind.I4, fromFloatBits: true);
                }
                Push(new WasmV128Expr(lanes, raw), TV128);
                return;
            }
        }
        var loaded = new Expr[4];
        for (var k = 0; k < 4; k++)
            loaded[k] = LoadV128Lane4(addr, offset + k * 4);
        Push(new WasmV128Expr(loaded), TV128);
    }

    private Expr LoadV128Lane4(WValue addr, int dispOffset)
    {
        var totalDisp = addr.Disp + dispOffset;
        if (addr.Expr is FrameAddrExpr fa)
        {
            var off = fa.Offset + totalDisp;
            if (StructSlotCovering(off) is { } cov)
            {
                var rel = off - cov.Offset;
                if (rel < 0 || rel + 4 > cov.Size) return new ConstExpr(0, ValueKind.I4);
                var loaded = _mem.Load(new AddressExpr(new LocalExpr(cov.Local!)), null, 0, rel, 4);
                return loaded ?? new ConstExpr(0, ValueKind.I4);
            }
            return _slots.ContainsKey(off) ? FrameLoad(off, 4, TI32) : new ConstExpr(0, ValueKind.I4);
        }
        return LoadFrom(addr, 4, dispOffset) ?? new ConstExpr(0, ValueKind.I4);
    }

    private (Expr Lane0, Expr?[]? Bytes) LoadV128Bytes4(WValue addr, int dispOffset)
    {
        var loaded = LoadFrom(addr, 4, dispOffset);
        if (loaded is not null && loaded.Type is { } lt && _mem.ValueSize(lt) == 4)
            return (loaded, null);
        if (addr.Expr is FrameAddrExpr fa)
        {
            var off = fa.Offset + addr.Disp + dispOffset;
            if (StructSlotCovering(off) is { } cov && cov.StructType is { } st && _mem.ValueSize(st) >= 4)
            {
                var bytes = new Expr?[4];
                for (var b = 0; b < 4; b++)
                    bytes[b] = _mem.Load(new AddressExpr(new LocalExpr(cov.Local!)), null, 0, off - cov.Offset + b, 1) ?? new ConstExpr(0, ValueKind.I4);
                return (loaded ?? new ConstExpr(0, ValueKind.I4), bytes);
            }
        }
        if (loaded is not null && loaded.Type is { } stt && _mem.ValueSize(stt) < 4)
        {
            var bytes = new Expr?[4];
            bytes[0] = loaded;
            for (var b = 1; b < 4; b++)
                bytes[b] = LoadFrom(addr, 1, dispOffset + b) ?? new ConstExpr(0, ValueKind.I4);
            return (loaded, bytes);
        }
        return (LoadV128Lane4(addr, dispOffset), null);
    }

    private void StoreV128ToMemory(WValue addr, int offset, WasmV128Expr vec)
    {
        if (addr.Expr is ConstExpr) return;
        for (var k = 0; k < 4; k++)
        {
            var laneOffset = offset + k * 4;
            var laneExpr = vec.Lanes[k];
            var laneWasm = laneExpr.Kind == ValueKind.R4 ? TF32 : TI32;
            if (addr.Expr is FrameAddrExpr fa)
            {
                var frameOff = fa.Offset + addr.Disp + laneOffset;
                if (StructSlotCovering(frameOff) is { } cov)
                {
                    var rel = frameOff - cov.Offset;
                    if (rel < 0 || rel + 4 > cov.Size) continue;
                }
            }
            if (StoreTo(addr.WithDisp(laneOffset), 4, new WValue(laneExpr, laneWasm)))
                continue;
            // Sub-4-byte struct fields (e.g. Color32 r,g,b,a or packed bools/shorts): split into byte writes
            var anyByteStored = false;
            for (var b = 0; b < 4; b++)
            {
                var bExpr = GetByteLane(vec, k * 4 + b);
                if (StoreTo(addr.WithDisp(laneOffset + b), 1, new WValue(bExpr, TI32)))
                    anyByteStored = true;
            }
            _ = anyByteStored;
        }
    }

    private WasmV128Expr AsV128(WValue v) => v.Expr is WasmV128Expr vec
        ? vec
        : new WasmV128Expr([v.Expr, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4)]);

    private static Expr AsFloatLane(WasmV128Expr vec, int lane)
    {
        if (vec.RawBytes is { } rb)
            return new FloatExpr(BitConverter.ToSingle(rb, lane * 4), single: true);
        var e = vec.Lanes[lane];
        if (e.Kind == ValueKind.R4) return e;
        if (e is ConstExpr c) return new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), single: true);
        return e;
    }

    private Expr AsIntLane(WasmV128Expr vec, int lane)
    {
        if (vec.RawBytes is { } rb)
            return new ConstExpr(BitConverter.ToInt32(rb, lane * 4), ValueKind.I4, fromFloatBits: true);
        var e = vec.Lanes[lane];
        if (e is FloatExpr fl) return new ConstExpr(BitConverter.SingleToInt32Bits((float)fl.Value), ValueKind.I4, fromFloatBits: true);
        return e;
    }

    private Expr AsDoubleLane(WasmV128Expr vec, int lane)
    {
        if (vec.RawBytes is { } rb)
            return new FloatExpr(BitConverter.ToDouble(rb, lane * 8), single: false);
        var lo = vec.Lanes[lane * 2];
        var hi = vec.Lanes[lane * 2 + 1];
        if (lo.Kind == ValueKind.R8) return lo;
        if (lo is ConstExpr lc && hi is ConstExpr hc)
        {
            var bits = (unchecked((uint)hc.Value) << 32) | unchecked((uint)lc.Value);
            return new FloatExpr(BitConverter.Int64BitsToDouble(unchecked((long)bits)), single: false);
        }
        return new ConvExpr(lo, _f.Double);
    }

    private Expr AsInt64Lane(WasmV128Expr vec, int lane)
    {
        if (vec.RawBytes is { } rb)
            return new ConstExpr(BitConverter.ToInt64(rb, lane * 8), ValueKind.I8);
        var lo = vec.Lanes[lane * 2];
        var hi = vec.Lanes[lane * 2 + 1];
        if (lo.Kind == ValueKind.I8) return lo;
        if (lo is ConstExpr lc && hi is ConstExpr hc)
            return new ConstExpr(unchecked((long)(((ulong)(uint)hc.Value << 32) | (uint)lc.Value)), ValueKind.I8);
        return new BinaryExpr(CilOpCodes.Or,
            new ConvExpr(lo, _f.UInt64),
            new ShiftExpr(CilOpCodes.Shl, new ConvExpr(hi, _f.UInt64), new ConstExpr(32, ValueKind.I4), true), ValueKind.I8);
    }

    private Expr GetByteLane(WasmV128Expr vec, int byteIdx)
    {
        if (vec.RawBytes is { } rb) return new ConstExpr(rb[byteIdx], ValueKind.I4);
        if (vec.ByteExprs is { } be && be[byteIdx] is { } b) return b;
        var lane = byteIdx / 4;
        var shift = (byteIdx & 3) * 8;
        var v = AsIntLane(vec, lane);
        if (v is ConstExpr c) return new ConstExpr((unchecked((uint)c.Value) >> shift) & 0xFF, ValueKind.I4);
        Expr shifted = shift == 0 ? v : new BinaryExpr(CilOpCodes.Shr_Un, v, new ConstExpr(shift, ValueKind.I4), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(0xFF, ValueKind.I4), ValueKind.I4);
    }

    private Expr GetShortLane(WasmV128Expr vec, int shortIdx)
    {
        if (vec.RawBytes is { } rb) return new ConstExpr(BitConverter.ToUInt16(rb, shortIdx * 2), ValueKind.I4);
        if (vec.ShortExprs is { } se && se[shortIdx] is { } s) return s;
        if (vec.ByteExprs is { } be && be[shortIdx * 2] is { } b0 && be[shortIdx * 2 + 1] is { } b1)
            return Pack2Bytes(b0, b1);
        var lane = shortIdx / 2;
        var shift = (shortIdx & 1) * 16;
        var v = AsIntLane(vec, lane);
        if (v is ConstExpr c) return new ConstExpr((unchecked((uint)c.Value) >> shift) & 0xFFFF, ValueKind.I4);
        Expr shifted = shift == 0 ? v : new BinaryExpr(CilOpCodes.Shr_Un, v, new ConstExpr(shift, ValueKind.I4), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4);
    }

    private Expr Pack2Bytes(Expr b0, Expr b1)
    {
        if (b0 is ConstExpr c0 && b1 is ConstExpr c1)
            return new ConstExpr(((c1.Value & 0xFF) << 8) | (c0.Value & 0xFF), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.Or,
            new BinaryExpr(CilOpCodes.And, b0, new ConstExpr(0xFF, ValueKind.I4), ValueKind.I4),
            new BinaryExpr(CilOpCodes.Shl, new BinaryExpr(CilOpCodes.And, b1, new ConstExpr(0xFF, ValueKind.I4), ValueKind.I4), new ConstExpr(8, ValueKind.I4), ValueKind.I4),
            ValueKind.I4);
    }

    private Expr Pack4Bytes(Expr b0, Expr b1, Expr b2, Expr b3)
    {
        if (b0 is ConstExpr c0 && b1 is ConstExpr c1 && b2 is ConstExpr c2 && b3 is ConstExpr c3)
        {
            var packed = (uint)((c0.Value & 0xFF) | ((c1.Value & 0xFF) << 8) | ((c2.Value & 0xFF) << 16) | ((c3.Value & 0xFF) << 24));
            return new ConstExpr(unchecked((int)packed), ValueKind.I4, fromFloatBits: true);
        }
        return Pack2Shorts(Pack2Bytes(b0, b1), Pack2Bytes(b2, b3));
    }

    private Expr Pack2Shorts(Expr s0, Expr s1)
    {
        if (s0 is ConstExpr c0 && s1 is ConstExpr c1)
            return new ConstExpr(unchecked((int)(((c1.Value & 0xFFFF) << 16) | (c0.Value & 0xFFFF))), ValueKind.I4, fromFloatBits: true);
        return new BinaryExpr(CilOpCodes.Or,
            new BinaryExpr(CilOpCodes.And, s0, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4),
            new BinaryExpr(CilOpCodes.Shl, new BinaryExpr(CilOpCodes.And, s1, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4), new ConstExpr(16, ValueKind.I4), ValueKind.I4),
            ValueKind.I4);
    }

    private WasmV128Expr ReplaceByteLane(WasmV128Expr vec, int lane, Expr newByte)
    {
        var bytes = new Expr?[16];
        for (var k = 0; k < 16; k++)
            bytes[k] = k == lane ? newByte : GetByteLane(vec, k);
        var lanes = (Expr[])vec.Lanes.Clone();
        var word = lane / 4;
        lanes[word] = Pack4Bytes(bytes[word * 4]!, bytes[word * 4 + 1]!, bytes[word * 4 + 2]!, bytes[word * 4 + 3]!);
        byte[]? raw = null;
        if (vec.RawBytes is { } rb && newByte is ConstExpr cb)
        {
            raw = (byte[])rb.Clone();
            raw[lane] = unchecked((byte)cb.Value);
        }
        return new WasmV128Expr(lanes, raw, byteExprs: bytes);
    }

    private WasmV128Expr ReplaceShortLane(WasmV128Expr vec, int lane, Expr newShort)
    {
        var shorts = new Expr?[8];
        for (var k = 0; k < 8; k++)
            shorts[k] = k == lane ? newShort : GetShortLane(vec, k);
        var lanes = (Expr[])vec.Lanes.Clone();
        var word = lane / 2;
        lanes[word] = Pack2Shorts(shorts[word * 2]!, shorts[word * 2 + 1]!);
        byte[]? raw = null;
        if (vec.RawBytes is { } rb && newShort is ConstExpr cs)
        {
            raw = (byte[])rb.Clone();
            raw[lane * 2] = unchecked((byte)cs.Value);
            raw[lane * 2 + 1] = unchecked((byte)(cs.Value >> 8));
        }
        return new WasmV128Expr(lanes, raw, shortExprs: shorts);
    }

    private void EmitI8x16Shuffle(byte[] indices)
    {
        var vb = AsV128(Pop());
        var va = AsV128(Pop());
        if (va.RawBytes is { } rb && vb.RawBytes is { } sb)
        {
            var outBytes = new byte[16];
            var rawLanes = new Expr[4];
            for (var k = 0; k < 16; k++)
            {
                var idx = indices[k] & 31;
                outBytes[k] = idx < 16 ? rb[idx] : sb[idx - 16];
            }
            for (var k = 0; k < 4; k++)
                rawLanes[k] = new ConstExpr(BitConverter.ToInt32(outBytes, k * 4), ValueKind.I4, fromFloatBits: true);
            Push(new WasmV128Expr(rawLanes, outBytes), TV128);
            return;
        }
        var bytes = new Expr?[16];
        for (var k = 0; k < 16; k++)
        {
            var idx = indices[k] & 31;
            bytes[k] = idx < 16 ? GetByteLane(va, idx) : GetByteLane(vb, idx - 16);
        }
        var lanes = new Expr[4];
        for (var w = 0; w < 4; w++)
        {
            var b0 = indices[w * 4] & 31;
            if ((b0 & 3) == 0 && (indices[w * 4 + 1] & 31) == b0 + 1
                && (indices[w * 4 + 2] & 31) == b0 + 2 && (indices[w * 4 + 3] & 31) == b0 + 3)
            {
                lanes[w] = b0 < 16 ? va.Lanes[b0 / 4] : vb.Lanes[(b0 - 16) / 4];
            }
            else
            {
                lanes[w] = Pack4Bytes(bytes[w * 4]!, bytes[w * 4 + 1]!, bytes[w * 4 + 2]!, bytes[w * 4 + 3]!);
            }
        }
        Push(new WasmV128Expr(lanes, byteExprs: bytes), TV128);
    }

    private void EmitF32x4Unary(Func<Expr, Expr> op)
    {
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++) lanes[k] = op(AsFloatLane(a, k));
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitF32x4Binary(Func<Expr, Expr, Expr> op)
    {
        var b = AsV128(Pop());
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++) lanes[k] = op(AsFloatLane(a, k), AsFloatLane(b, k));
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitF32x4Compare(Condition cond)
    {
        var b = AsV128(Pop());
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++)
            lanes[k] = new CondSelectExpr(new CompareExpr(cond, AsFloatLane(a, k), AsFloatLane(b, k)),
                new ConstExpr(-1, ValueKind.I4), new ConstExpr(0, ValueKind.I4), _f.Int32);
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitF64x2Unary(Func<Expr, Expr> op)
    {
        var a = AsV128(Pop());
        var d0 = op(AsDoubleLane(a, 0));
        var d1 = op(AsDoubleLane(a, 1));
        Push(new WasmV128Expr([d0, new ConstExpr(0, ValueKind.I4), d1, new ConstExpr(0, ValueKind.I4)]), TV128);
    }

    private void EmitF64x2Binary(Func<Expr, Expr, Expr> op)
    {
        var b = AsV128(Pop());
        var a = AsV128(Pop());
        var d0 = op(AsDoubleLane(a, 0), AsDoubleLane(b, 0));
        var d1 = op(AsDoubleLane(a, 1), AsDoubleLane(b, 1));
        Push(new WasmV128Expr([d0, new ConstExpr(0, ValueKind.I4), d1, new ConstExpr(0, ValueKind.I4)]), TV128);
    }

    private void EmitI32x4Unary(Func<Expr, Expr> op)
    {
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++) lanes[k] = op(AsIntLane(a, k));
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitI32x4Binary(Func<Expr, Expr, Expr> op)
    {
        var b = AsV128(Pop());
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++) lanes[k] = op(AsIntLane(a, k), AsIntLane(b, k));
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitI32x4Shift(CilOpCode op)
    {
        var shift = SpillIfImpure(new BinaryExpr(CilOpCodes.And, As(Pop(), ValueKind.I4), new ConstExpr(31, ValueKind.I4), ValueKind.I4), _f.Int32);
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++) lanes[k] = new BinaryExpr(op, AsIntLane(a, k), shift, ValueKind.I4);
        Push(new WasmV128Expr(lanes), TV128);
    }

    private void EmitI32x4Compare(Condition cond)
    {
        var b = AsV128(Pop());
        var a = AsV128(Pop());
        var lanes = new Expr[4];
        for (var k = 0; k < 4; k++)
            lanes[k] = new CondSelectExpr(new CompareExpr(cond, AsIntLane(a, k), AsIntLane(b, k)),
                new ConstExpr(-1, ValueKind.I4), new ConstExpr(0, ValueKind.I4), _f.Int32);
        Push(new WasmV128Expr(lanes), TV128);
    }

    private Expr SpillIfImpure(Expr e, TypeSignature type)
    {
        if (e is ConstExpr or FloatExpr or LocalExpr or ArgExpr or StaticFieldExpr or FieldExpr) return e;
        var l = NewLocal(type);
        Expr.EmitAs(ctx, e, type);
        ctx.IL.Add(CilOpCodes.Stloc, l);
        return new LocalExpr(l);
    }
}
