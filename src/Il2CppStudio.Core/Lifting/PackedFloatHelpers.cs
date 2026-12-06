using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Shared mid-level IR helpers for packing and unpacking 2/3/4-float SIMD and stack values
/// (<see cref="UnityEngine.Vector2"/>, <see cref="UnityEngine.Vector3"/>, <see cref="UnityEngine.Vector4"/>,
/// <see cref="UnityEngine.Quaternion"/>, <see cref="UnityEngine.Color"/>) across x86, x64, ARM64, and ARMv7 lifters.
/// </summary>
internal static class PackedFloatHelpers
{
    /// <summary>
    /// Emits a <c>newobj</c> constructor call for Unity 2/3/4-float structs when the lane count matches.
    /// Returns <c>true</c> if emitted, <c>false</c> otherwise.
    /// </summary>
    public static bool TryEmitPackedFloatStructCtor(EmitContext ctx, TypeSignature type, IReadOnlyList<Expr> lanes)
    {
        var expectedLanes = type.FullName switch
        {
            "UnityEngine.Vector2" => 2,
            "UnityEngine.Vector3" => 3,
            "UnityEngine.Vector4" or "UnityEngine.Quaternion" or "UnityEngine.Color" => 4,
            _ => 0,
        };
        if (expectedLanes == 0 || lanes.Count < expectedLanes)
            return false;

        var single = ctx.Module.CorLibTypeFactory.Single;
        var paramTypes = new TypeSignature[expectedLanes];
        for (var i = 0; i < expectedLanes; i++)
        {
            paramTypes[i] = single;
            Expr.EmitAs(ctx, lanes[i], single);
        }
        var ctor = new MemberReference(
            type.ToTypeDefOrRef(),
            ".ctor",
            MethodSignature.CreateInstance(ctx.Module.CorLibTypeFactory.Void, paramTypes));
        ctx.IL.Add(CilOpCodes.Newobj, ctor);
        return true;
    }

    /// <summary>
    /// Fast path when every float lane references consecutive fields or chunks of the same whole struct expression.
    /// </summary>
    public static bool TryEmitWholeStructFromLanes(
        EmitContext ctx,
        TypeSignature type,
        IReadOnlyList<Expr> lanes,
        int elemSize,
        MemoryResolver? mem,
        Func<Expr, Expr, bool> sameValue)
    {
        if (lanes.Count == 0) return false;
        Expr? wholeSource = null;
        var td = mem is not null ? mem.TypeDefOf(type) : -1;
        for (var i = 0; i < lanes.Count; i++)
        {
            Expr? src = null;
            if (lanes[i] is StructChunkExpr sc && sc.Offset == i * elemSize)
                src = sc.Source;
            else if (lanes[i] is FieldExpr fe)
            {
                if (td >= 0 && mem is not null && fe.Instance.Type is not null
                    && SignatureComparer.Default.Equals(fe.Instance.Type, type))
                {
                    if (mem.StructField(fe.Instance, td, i * elemSize) is FieldExpr expected
                        && expected.Field.Name == fe.Field.Name)
                        src = fe.Instance;
                }
                else
                {
                    src = fe.Instance;
                }
            }
            if (src is null || src.Type is null || !SignatureComparer.Default.Equals(src.Type, type))
                return false;
            if (wholeSource is null) wholeSource = src;
            else if (!sameValue(wholeSource, src)) return false;
        }
        if (wholeSource is null) return false;
        wholeSource.Emit(ctx);
        return true;
    }

    /// <summary>
    /// Materializes a struct value from component float lanes: tries whole-struct forwarding first,
    /// then <see cref="TryEmitPackedFloatStructCtor"/> for Unity vector/quaternion/color structs,
    /// falling back to a temporary local with per-lane field stores.
    /// </summary>
    public static void EmitStructFromFloatLanes(
        EmitContext ctx,
        TypeSignature type,
        IReadOnlyList<Expr> lanes,
        int elemSize,
        MemoryResolver mem,
        Func<TypeSignature, CilLocalVariable> newLocal,
        Func<Expr, Expr, bool> sameValue)
    {
        if (TryEmitWholeStructFromLanes(ctx, type, lanes, elemSize, mem, sameValue))
            return;
        if (elemSize == 4 && TryEmitPackedFloatStructCtor(ctx, type, lanes))
            return;

        var local = newLocal(type);
        var target = new LocalExpr(local);
        var addr = new AddressExpr(target);
        var td = mem.TypeDefOf(type);
        for (var i = 0; i < lanes.Count; i++)
        {
            var off = i * elemSize;
            if (mem.Store(ctx, addr, null, 0, off, elemSize, lanes[i]))
                continue;
            if (td >= 0 && mem.StructField(target, td, off) is FieldExpr fe && fe.Type is not null)
            {
                new AddressExpr(fe.Instance).Emit(ctx);
                Expr.EmitAs(ctx, lanes[i], fe.Type);
                ctx.IL.Add(CilOpCodes.Stfld, fe.Field);
            }
        }
        ctx.IL.Add(CilOpCodes.Ldloc, local);
    }

    /// <summary>
    /// Stores a packed multi-lane expression (<see cref="PackedFloatsExpr"/>, <see cref="PackedFloat4Expr"/>,
    /// <see cref="VectorConstExpr"/>, <see cref="PackedIntsExpr"/>, or <see cref="PackedBytesExpr"/>)
    /// into a struct memory address at <paramref name="baseOff"/>.
    /// </summary>
    public static bool StorePackedExprToStructAddr(
        EmitContext ctx,
        AddressExpr addr,
        int baseOff,
        int structSize,
        Expr packed,
        MemoryResolver mem)
    {
        switch (packed)
        {
            case PackedFloatsExpr pf:
                var ok2 = mem.Store(ctx, addr, null, 0, baseOff, 4, pf.Lane0);
                if (baseOff + 4 < structSize)
                    ok2 &= mem.Store(ctx, addr, null, 0, baseOff + 4, 4, pf.Lane1);
                return ok2;
            case PackedFloat4Expr pf4:
                var ok4 = mem.Store(ctx, addr, null, 0, baseOff, 4, pf4.Lane0);
                if (baseOff + 4 < structSize) ok4 &= mem.Store(ctx, addr, null, 0, baseOff + 4, 4, pf4.Lane1);
                if (baseOff + 8 < structSize) ok4 &= mem.Store(ctx, addr, null, 0, baseOff + 8, 4, pf4.Lane2);
                if (baseOff + 12 < structSize) ok4 &= mem.Store(ctx, addr, null, 0, baseOff + 12, 4, pf4.Lane3);
                return ok4;
            case VectorConstExpr vc:
                var lanes = Math.Min(4, (Math.Max(4, structSize - baseOff) + 3) / 4);
                var okVc = true;
                for (var lane = 0; lane < lanes; lane++)
                    if (baseOff + lane * 4 < structSize)
                        okVc &= mem.Store(ctx, addr, null, 0, baseOff + lane * 4, 4, vc.Lane(lane));
                return okVc;
            case PackedIntsExpr pi:
                var okPi = mem.Store(ctx, addr, null, 0, baseOff, 4, pi.Lo);
                if (baseOff + 4 < structSize)
                    okPi &= mem.Store(ctx, addr, null, 0, baseOff + 4, 4, pi.Hi);
                return okPi;
            case PackedBytesExpr pb:
                var okPb = mem.Store(ctx, addr, null, 0, baseOff, 1, pb.Lo);
                if (baseOff + 1 < structSize)
                    okPb &= mem.Store(ctx, addr, null, 0, baseOff + 1, 1, pb.Hi);
                return okPb;
            default:
                return false;
        }
    }

    /// <summary>
    /// Attempts to load a <see cref="PackedFloatsExpr"/> (8 bytes) or <see cref="PackedFloat4Expr"/> (16 bytes)
    /// from consecutive scalar float stack slots starting at <paramref name="baseKey"/>.
    /// </summary>
    public static Expr? TryLoadPackedFloatFromSlots(
        IReadOnlyDictionary<long, Expr> slots,
        long baseKey,
        int byteSize,
        TypeSignature singleType)
    {
        if (byteSize == 8 && slots.TryGetValue(baseKey, out var s0) && slots.TryGetValue(baseKey + 4, out var s1))
        {
            if ((s0.Kind == ValueKind.R4 || s1.Kind == ValueKind.R4)
                && AsFloat32(s0) is { } f0 && AsFloat32(s1) is { } f1)
                return new PackedFloatsExpr(f0, f1, singleType);
        }
        if (byteSize == 16)
        {
            if (slots.TryGetValue(baseKey, out var b0) && b0 is VectorConstExpr vc)
                return new PackedFloat4Expr(vc.Lane(0), vc.Lane(1), vc.Lane(2), vc.Lane(3), singleType);

            if (slots.TryGetValue(baseKey, out var p0) && p0 is PackedFloatsExpr pf0
                && slots.TryGetValue(baseKey + 8, out var p2) && p2 is PackedFloatsExpr pf1)
                return new PackedFloat4Expr(pf0.Lane0, pf0.Lane1, pf1.Lane0, pf1.Lane1, singleType);

            if (slots.TryGetValue(baseKey, out var l0)
                && slots.TryGetValue(baseKey + 4, out var l1)
                && slots.TryGetValue(baseKey + 8, out var l2)
                && slots.TryGetValue(baseKey + 12, out var l3)
                && (l0.Kind == ValueKind.R4 || l1.Kind == ValueKind.R4 || l2.Kind == ValueKind.R4 || l3.Kind == ValueKind.R4)
                && AsFloat32(l0) is { } f0 && AsFloat32(l1) is { } f1
                && AsFloat32(l2) is { } f2 && AsFloat32(l3) is { } f3)
            {
                return new PackedFloat4Expr(f0, f1, f2, f3, singleType);
            }
        }
        return null;
    }

    /// <summary>Reinterprets a 32-bit float expression or bit-constant integer as <see cref="ValueKind.R4"/>.</summary>
    public static Expr? AsFloat32(Expr e) => e.Kind == ValueKind.R4
        ? e
        : e is ConstExpr { Kind: ValueKind.I4 } c
            ? new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), single: true)
            : null;

    /// <summary>Expands a sequence of chunk expressions (including packed 2/4-float and vector constants) into individual 4-byte lanes.</summary>
    public static List<Expr> ExpandPackedToFloatLanes(IEnumerable<Expr> chunks)
    {
        var lanes = new List<Expr>(4);
        foreach (var ch in chunks)
        {
            switch (ch)
            {
                case PackedFloatsExpr pf:
                    lanes.Add(pf.Lane0);
                    lanes.Add(pf.Lane1);
                    break;
                case PackedFloat4Expr pf4:
                    lanes.Add(pf4.Lane0);
                    lanes.Add(pf4.Lane1);
                    lanes.Add(pf4.Lane2);
                    lanes.Add(pf4.Lane3);
                    break;
                case VectorConstExpr vc:
                    for (var i = 0; i < vc.Lanes.Count; i++) lanes.Add(vc.Lane(i));
                    break;
                default:
                    lanes.Add(ch);
                    break;
            }
        }
        return lanes;
    }

    public static bool TryStorePackedFloat4ToStructLocal(
        EmitContext ctx,
        MemoryResolver mem,
        CilLocalVariable targetStruct,
        PackedFloat4Expr pf4)
    {
        if (mem.TypeDefOf(targetStruct.VariableType) is not (var td and >= 0)) return false;
        var fields = new FieldExpr[4];
        var targetExpr = new LocalExpr(targetStruct);
        for (var i = 0; i < 4; i++)
        {
            if (mem.StructField(targetExpr, td, i * 4, desiredSize: 4) is not FieldExpr f || f.Type is null || f.Kind != ValueKind.R4)
                return false;
            fields[i] = f;
        }
        var lanes = new[] { pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3 };
        for (var i = 0; i < 4; i++)
        {
            ctx.IL.Add(CilOpCodes.Ldloca, targetStruct);
            Expr.EmitAs(ctx, lanes[i], fields[i].Type!);
            ctx.IL.Add(CilOpCodes.Stfld, fields[i].Field);
        }
        return true;
    }

    public static bool TryStoreStructToFloat4Locals(
        EmitContext ctx,
        MemoryResolver mem,
        Expr structExpr,
        (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) quad)
    {
        if (structExpr.Type is null || mem.TypeDefOf(structExpr.Type) is not (var td and >= 0)) return false;
        var fields = new FieldExpr[4];
        for (var i = 0; i < 4; i++)
        {
            if (mem.StructField(structExpr, td, i * 4, desiredSize: 4) is not FieldExpr f || f.Kind != ValueKind.R4)
                return false;
            fields[i] = f;
        }
        var locals = new[] { quad.L0, quad.L1, quad.L2, quad.L3 };
        for (var i = 0; i < 4; i++)
        {
            Expr.EmitAs(ctx, fields[i], locals[i].VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, locals[i]);
        }
        return true;
    }
}
