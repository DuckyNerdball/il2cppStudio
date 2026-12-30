using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Call to a System.Math method (Sqrt, Abs, Max, Min) reconstructed from a native instruction or CRT call.</summary>
public sealed class MathCallExpr(string name, TypeSignature type, params Expr[] args) : Expr
{
    internal override IReadOnlyList<Expr> Children => args;
    public string Name => name;
    public IReadOnlyList<Expr> Args => args;

    /// <summary>
    /// For Round only: emit Math.Round(x, MidpointRounding.AwayFromZero) (C round semantics,
    /// ties away from zero) instead of the default banker's rounding (ties to even, which is
    /// what SSE roundsd mode 0, ARM FRINTN/FCVTNS and Wasm nearest actually compute).
    /// </summary>
    public bool RoundAwayFromZero { get; init; }

    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    public override string Describe() => $"Math.{name}(…)";

    public override void Emit(EmitContext ctx)
    {
        foreach (var a in args) EmitAs(ctx, a, type, numeric: true);
        var module = ctx.Module;
        var math = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "Math");
        if (RoundAwayFromZero)
        {
            // MidpointRounding.AwayFromZero == 1.
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            var mode = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "MidpointRounding")
                .ToTypeSignature(true);
            var sig = MethodSignature.CreateStatic(type, [type, mode]);
            ctx.IL.Add(CilOpCodes.Call, new MemberReference(math, name, sig));
            return;
        }
        var plainSig = MethodSignature.CreateStatic(type, Enumerable.Repeat(type, args.Length));
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(math, name, plainSig));
    }
}

/// <summary>
/// Call to System.Numerics.BitOperations reconstructed from a bit-count
/// instruction. The instruction and the API agree exactly, including the
/// zero-input result (operand width for leading/trailing zero count).
/// </summary>
public sealed class BitOperationExpr(string name, TypeSignature operandType, TypeSignature resultType, Expr operand) : Expr
{
    internal override IReadOnlyList<Expr> Children => [operand];
    public string Name => name;
    public TypeSignature OperandType => operandType;
    public Expr Operand => operand;
    public override TypeSignature Type => resultType;
    public override ValueKind Kind => ValueKind.I4;
    public override string Describe() => $"BitOperations.{name}(…)";

    public override void Emit(EmitContext ctx)
    {
        EmitAs(ctx, operand, operandType, numeric: true);
        var module = ctx.Module;
        var type = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Numerics", "BitOperations");
        var sig = MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [operandType]);
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(type, name, sig));
    }
}

/// <summary>
/// High half of a full 64x64 multiply (<c>mul</c>/<c>imul</c> one-operand form,
/// RDX result). The three-argument <c>Math.BigMul</c> overload is absent from
/// the Unity/.NET Framework reference profiles this output compiles against,
/// so the exact high half is spelled with 32-bit limb arithmetic instead:
/// unsigned decomposition first, then the sign correction
/// <c>high - (b &amp; (a &gt;&gt; 63)) - (a &amp; (b &gt;&gt; 63))</c> for the signed form.
/// A wrapping 64-bit multiply would silently drop the high bits.
/// </summary>
public sealed class MulHiExpr(Expr left, Expr right, bool signed, TypeSignature type) : Expr
{
    internal override IReadOnlyList<Expr> Children => [left, right];
    public Expr Left => left;
    public Expr Right => right;
    public bool Signed => signed;
    public override TypeSignature Type => type;
    public override ValueKind Kind => ValueKind.I8;
    public override string Describe() => $"mulhi({left.Describe()}, {right.Describe()})";

    public override void Emit(EmitContext ctx)
    {
        var f = ctx.Module.CorLibTypeFactory;
        var newLocal = ctx.NewLocal
            ?? throw new InvalidOperationException("MulHiExpr emission needs a local allocator");
        var a = newLocal(f.UInt64);
        var b = newLocal(f.UInt64);
        EmitAs(ctx, left, type, numeric: true);
        ctx.IL.Add(CilOpCodes.Stloc, a);
        EmitAs(ctx, right, type, numeric: true);
        ctx.IL.Add(CilOpCodes.Stloc, b);

        // Partial products of the 32-bit limbs; each fits in 64 bits exactly.
        var p0 = LimbProduct(ctx, newLocal, a, b, shiftA: false, shiftB: false);
        var p1 = LimbProduct(ctx, newLocal, a, b, shiftA: false, shiftB: true);
        var p2 = LimbProduct(ctx, newLocal, a, b, shiftA: true, shiftB: false);
        var p3 = LimbProduct(ctx, newLocal, a, b, shiftA: true, shiftB: true);

        // carry = ((p0 >> 32) + (p1 & mask) + (p2 & mask)) >> 32
        ShiftRight32(ctx, p0);
        MaskLow32(ctx, p1);
        ctx.IL.Add(CilOpCodes.Add);
        MaskLow32(ctx, p2);
        ctx.IL.Add(CilOpCodes.Add);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
        ctx.IL.Add(CilOpCodes.Shr_Un);
        var carry = newLocal(f.UInt64);
        ctx.IL.Add(CilOpCodes.Stloc, carry);

        // high = p3 + (p1 >> 32) + (p2 >> 32) + carry
        ctx.IL.Add(CilOpCodes.Ldloc, p3);
        ShiftRight32(ctx, p1);
        ctx.IL.Add(CilOpCodes.Add);
        ShiftRight32(ctx, p2);
        ctx.IL.Add(CilOpCodes.Add);
        ctx.IL.Add(CilOpCodes.Ldloc, carry);
        ctx.IL.Add(CilOpCodes.Add);

        if (signed)
        {
            // Arithmetic sign masks: all-ones exactly when the operand is negative.
            ctx.IL.Add(CilOpCodes.Ldloc, b);
            ctx.IL.Add(CilOpCodes.Ldloc, a);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 63);
            ctx.IL.Add(CilOpCodes.Shr);
            ctx.IL.Add(CilOpCodes.And);
            ctx.IL.Add(CilOpCodes.Sub);
            ctx.IL.Add(CilOpCodes.Ldloc, a);
            ctx.IL.Add(CilOpCodes.Ldloc, b);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 63);
            ctx.IL.Add(CilOpCodes.Shr);
            ctx.IL.Add(CilOpCodes.And);
            ctx.IL.Add(CilOpCodes.Sub);
        }
    }

    private static CilLocalVariable LimbProduct(
        EmitContext ctx, Func<TypeSignature, CilLocalVariable> newLocal,
        CilLocalVariable a, CilLocalVariable b, bool shiftA, bool shiftB)
    {
        Limb(ctx, a, shiftA);
        Limb(ctx, b, shiftB);
        ctx.IL.Add(CilOpCodes.Mul);
        var product = newLocal(ctx.Module.CorLibTypeFactory.UInt64);
        ctx.IL.Add(CilOpCodes.Stloc, product);
        return product;
    }

    private static void Limb(EmitContext ctx, CilLocalVariable value, bool high)
    {
        ctx.IL.Add(CilOpCodes.Ldloc, value);
        if (high)
        {
            ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
            ctx.IL.Add(CilOpCodes.Shr_Un);
        }
        else
        {
            ctx.IL.Add(CilOpCodes.Ldc_I8, 0xFFFF_FFFFL);
            ctx.IL.Add(CilOpCodes.And);
        }
    }

    private static void ShiftRight32(EmitContext ctx, CilLocalVariable value)
    {
        ctx.IL.Add(CilOpCodes.Ldloc, value);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
        ctx.IL.Add(CilOpCodes.Shr_Un);
    }

    private static void MaskLow32(EmitContext ctx, CilLocalVariable value)
    {
        ctx.IL.Add(CilOpCodes.Ldloc, value);
        ctx.IL.Add(CilOpCodes.Ldc_I8, 0xFFFF_FFFFL);
        ctx.IL.Add(CilOpCodes.And);
    }
}
