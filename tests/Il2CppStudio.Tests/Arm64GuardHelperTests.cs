using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic A64 guard-helper body shapes only: hand-encoded words, no
/// real binaries. Each matcher is an exact sequence; the decline
/// fixtures pin the legs that carry the identity (tested register,
/// element-descriptor offset, length offset, unsigned bounds
/// condition, and no return path after a cold call).
/// </summary>
public sealed class Arm64GuardHelperTests
{
    private static List<Arm64Insn> Insns(params uint[] words) =>
        words.Select((w, i) => new Arm64Insn(0x1000 + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();

    [Fact]
    public void NullCheckShapeIsCbzRetColdCall()
    {
        // cbz x0, +8; ret; str x30, [sp, #-16]!; bl +16
        Assert.True(Arm64BlockTranslator.NullCheckShape(
            Insns(0xB4000040u, 0xD65F03C0u, 0xF81F0FFEu, 0x94000004u)));
    }

    [Fact]
    public void NullCheckDeclinesOtherRegisterAndReturnPath()
    {
        // cbz x1, +8; ret; str x30, [sp, #-16]!; bl +16
        Assert.False(Arm64BlockTranslator.NullCheckShape(
            Insns(0xB4000041u, 0xD65F03C0u, 0xF81F0FFEu, 0x94000004u)));
        // Cold call followed by an epilogue is a conditional call.
        Assert.False(Arm64BlockTranslator.NullCheckShape(
            Insns(0xB4000040u, 0xD65F03C0u, 0xF81F0FFEu, 0x94000004u,
                0xF84107FEu, 0xD65F03C0u)));
        // cbnz inverts the guard.
        Assert.False(Arm64BlockTranslator.NullCheckShape(
            Insns(0xB5000040u, 0xD65F03C0u, 0xF81F0FFEu, 0x94000004u)));
    }

    [Fact]
    public void ArrayStoreCheckShapeReadsElementDescriptor()
    {
        // str x30, [sp, #-16]!; cbz x1, done; ldr x8, [x0];
        // mov x0, x1; ldr x8, [x8, #64]; mov x1, x8; bl +16;
        // cbz x0, cold; done: ldr x30, [sp], #16; ret;
        // cold: bl +16; mov x1, xzr; bl +16
        Assert.True(Arm64BlockTranslator.ArrayStoreCheckShape(Insns(
            0xF81F0FFEu, 0xB40000E1u, 0xF9400008u, 0xAA0103E0u,
            0xF9402108u, 0xAA0803E1u, 0x94000004u, 0xB4000060u,
            0xF84107FEu, 0xD65F03C0u, 0x94000004u, 0xAA1F03E1u,
            0x94000004u)));
    }

    [Fact]
    public void ArrayStoreCheckDeclinesWrongElementOffset()
    {
        // Element descriptor at #72 instead of #64 declines.
        Assert.False(Arm64BlockTranslator.ArrayStoreCheckShape(Insns(
            0xF81F0FFEu, 0xB40000E1u, 0xF9400008u, 0xAA0103E0u,
            0xF9402508u, 0xAA0803E1u, 0x94000004u, 0xB4000060u,
            0xF84107FEu, 0xD65F03C0u, 0x94000004u, 0xAA1F03E1u,
            0x94000004u)));
        // A null test on the array instead of the value declines.
        Assert.False(Arm64BlockTranslator.ArrayStoreCheckShape(Insns(
            0xF81F0FFEu, 0xB40000E0u, 0xF9400008u, 0xAA0103E0u,
            0xF9402108u, 0xAA0803E1u, 0x94000004u, 0xB4000060u,
            0xF84107FEu, 0xD65F03C0u, 0x94000004u, 0xAA1F03E1u,
            0x94000004u)));
    }

    [Fact]
    public void ArrayElementStoreShapeBothBarrierOrders()
    {
        // str x30, [sp, #-16]!; ldr w8, [x0, #24]; cmp w1, w8;
        // b.hs cold; add x0, x0, x1, lsl #3; str x2, [x0, #32]!;
        // mov x1, x2; b +8; cold: str x30, [sp, #-16]!; bl +16
        Assert.True(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9401808u, 0x6B08003Fu, 0x540000A2u,
            0x8B010C00u, 0xF8020C02u, 0xAA0203E1u, 0x14000002u,
            0xF81F0FFEu, 0x94000004u)));
        // Link register restored before the barrier tail call;
        Assert.True(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9401808u, 0x6B08003Fu, 0x540000C2u,
            0x8B010C00u, 0xF8020C02u, 0xAA0203E1u, 0xF84107FEu,
            0x14000002u, 0x94000004u)));
        // No prologue; cold leg saves the link register itself.
        Assert.True(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xB9401808u, 0x6B08003Fu, 0x540000A2u, 0x8B010C00u,
            0xAA0203E1u, 0xF8020C02u, 0x14000002u, 0xF81F0FFEu,
            0x94000004u)));
        // Barrier argument moved before the store.
        Assert.True(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9401808u, 0x6B08003Fu, 0x540000A2u,
            0x8B010C00u, 0xAA0203E1u, 0xF8020C02u, 0x14000002u,
            0xF81F0FFEu, 0x94000004u)));
    }

    [Fact]
    public void ArrayElementStoreDeclinesWrongLengthOffsetAndCondition()
    {
        // Length at #32 instead of #24 declines.
        Assert.False(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9402008u, 0x6B08003Fu, 0x540000C2u,
            0x8B010C00u, 0xF8020C02u, 0xAA0203E1u, 0x14000002u,
            0xF81F0FFEu, 0x94000004u)));
        // b.lo (signed/unsigned below) is not the bounds leg.
        Assert.False(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9401808u, 0x6B08003Fu, 0x540000C3u,
            0x8B010C00u, 0xF8020C02u, 0xAA0203E1u, 0x14000002u,
            0xF81F0FFEu, 0x94000004u)));
        // Element offset #24 instead of #32 declines.
        Assert.False(Arm64BlockTranslator.ArrayElementStoreShape(Insns(
            0xF81F0FFEu, 0xB9401808u, 0x6B08003Fu, 0x540000C2u,
            0x8B010C00u, 0xF8018C02u, 0xAA0203E1u, 0x14000002u,
            0xF81F0FFEu, 0x94000004u)));
    }
}

public sealed class Arm64AtomicExchangeTests
{
    private static List<Arm64Insn> Insns(params uint[] words) =>
        words.Select((w, i) => new Arm64Insn(0x1000 + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();

    [Fact]
    public void AtomicExchangeRefShapeIsExactLoop()
    {
        // stp x30, x19, [sp, #-16]!; ldaxr x19, [x0];
        // stlxr w8, x1, [x0]; cbnz w8, loop; dmb ish; bl +16;
        // mov x0, x19; ldp x30, x19, [sp], #16; ret
        Assert.True(Arm64BlockTranslator.AtomicExchangeRefShape(Insns(
            0xA9BF4FFEu, 0xC85FFC13u, 0xC808FC01u, 0x35FFFFC8u,
            0xD5033BBFu, 0x94000004u, 0xAA1303E0u, 0xA8C14FFEu,
            0xD65F03C0u)));
    }

    [Fact]
    public void AtomicExchangeRefDeclinesNonAcquireLoad()
    {
        // ldxr instead of ldaxr drops the acquire leg and declines.
        Assert.False(Arm64BlockTranslator.AtomicExchangeRefShape(Insns(
            0xA9BF4FFEu, 0xC85F7C13u, 0xC808FC01u, 0x35FFFFC8u,
            0xD5033BBFu, 0x94000004u, 0xAA1303E0u, 0xA8C14FFEu,
            0xD65F03C0u)));
    }
}
