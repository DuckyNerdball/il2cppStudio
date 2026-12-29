using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Class-initialisation guard identity legs: a flag-offset load
/// through an unproven base is boilerplate only when the zero edge
/// calls the initialisation helper with that same base. The offset
/// alone, a different argument register, another helper kind, or
/// any other substantive act on the zero edge declines, so a real
/// field test at the same offset stays visible residue.
/// </summary>
public sealed class Arm64ClassInitGuardTests
{
    private static List<Arm64Insn> Insns(params uint[] words) =>
        words.Select((w, i) => new Arm64Insn(0x1000UL + (ulong)(i * 4),
            Arm64Instruction.Decode(w))).ToList();

    private static bool Shape(List<Arm64Insn> insns, int baseReg,
        Arm64HelperKind kind = Arm64HelperKind.ClassInit) =>
        Arm64BlockTranslator.IsClassInitGuardShape(insns, 0, insns.Count,
            baseReg, _ => kind, out _);

    [Fact]
    public void FlagOffsetsAreExact()
    {
        Assert.True(Arm64BlockTranslator.IsInitFlagLoad(0xE4, 4));
        Assert.True(Arm64BlockTranslator.IsInitFlagLoad(0xE0, 4));
        Assert.False(Arm64BlockTranslator.IsInitFlagLoad(0xE4, 8));
        Assert.False(Arm64BlockTranslator.IsInitFlagLoad(0xE4, 1));
        Assert.False(Arm64BlockTranslator.IsInitFlagLoad(0xB8, 4));
        Assert.False(Arm64BlockTranslator.IsInitFlagLoad(0x130, 4));
    }

    [Fact]
    public void MoveBaseIntoX0ThenInitCallIsGuard()
    {
        // mov x0, x8; bl +16
        Assert.True(Shape(Insns(0xAA0803E0u, 0x94000004u), baseReg: 8));
    }

    [Fact]
    public void BaseAlreadyInX0IsGuard()
    {
        Assert.True(Shape(Insns(0x94000004u), baseReg: 0));
    }

    [Fact]
    public void IndependentMaterialisationAroundGuardIsAllowed()
    {
        // ldr x20, [x20]; mov x0, x8; bl +16; b +8
        Assert.True(Shape(Insns(0xF9400294u, 0xAA0803E0u, 0x94000004u, 0x14000002u),
            baseReg: 8));
    }

    [Fact]
    public void AddZeroBaseIntoX0ThenInitCallIsGuard()
    {
        // add x0, x8, #0; bl +16
        Assert.True(Shape(Insns(0x91000100u, 0x94000004u), baseReg: 8));
    }

    [Fact]
    public void AddDisplacedBaseIntoX0Declines()
    {
        // add x0, x8, #16; bl +16: a displaced pointer is not the
        // descriptor the flag load read through.
        Assert.False(Shape(Insns(0x91004100u, 0x94000004u), baseReg: 8));
    }

    [Fact]
    public void DifferentArgumentRegisterDeclines()
    {
        // mov x0, x9; bl +16, but the flag base is x8
        Assert.False(Shape(Insns(0xAA0903E0u, 0x94000004u), baseReg: 8));
    }

    [Fact]
    public void OtherHelperKindDeclines()
    {
        Assert.False(Shape(Insns(0xAA0803E0u, 0x94000004u), baseReg: 8,
            Arm64HelperKind.Unknown));
        Assert.False(Shape(Insns(0xAA0803E0u, 0x94000004u), baseReg: 8,
            Arm64HelperKind.WriteBarrier));
    }

    [Fact]
    public void StoreOnZeroEdgeDeclines()
    {
        // mov x0, x8; str x0, [x1, #16]; bl +16
        Assert.False(Shape(Insns(0xAA0803E0u, 0xF9000820u, 0x94000004u),
            baseReg: 8));
    }

    [Fact]
    public void ReloadedX0Declines()
    {
        // mov x0, x8; ldr x0, [x1, #16]; bl +16
        Assert.False(Shape(Insns(0xAA0803E0u, 0xF9400820u, 0x94000004u),
            baseReg: 8));
    }

    [Fact]
    public void SecondCallDeclines()
    {
        Assert.False(Shape(Insns(0xAA0803E0u, 0x94000004u, 0x94000004u),
            baseReg: 8));
    }

    [Fact]
    public void NoCallDeclines()
    {
        Assert.False(Shape(Insns(0xAA0803E0u), baseReg: 8));
    }

    private static byte[] Words(params uint[] words) =>
        words.SelectMany(w => BitConverter.GetBytes(w)).ToArray();

    [Fact]
    public void InitializeClassWrapperShapeIsExact()
    {
        // stp x30, x19, [sp, #-16]!; mov x19, x0; bl +16;
        // ldr x0, [x19, #216]; cbnz x0, +16; mov x0, x19;
        // ldp x30, x19, [sp], #16; ret
        Assert.True(Arm64BlockTranslator.IsInitializeClassWrapperShape(Words(
            0xA9BF4FFEu, 0xAA0003F3u, 0x94000004u, 0xF9406E60u,
            0xB5000080u, 0xAA1303E0u, 0xA8C14FFEu, 0xD65F03C0u)));
    }

    [Fact]
    public void InitializeClassWrapperWrongOffsetDeclines()
    {
        // Same wrapper but the tested load is at +224, not the
        // initialisation-exception handle at +216.
        Assert.False(Arm64BlockTranslator.IsInitializeClassWrapperShape(Words(
            0xA9BF4FFEu, 0xAA0003F3u, 0x94000004u, 0xF9407260u,
            0xB5000080u, 0xAA1303E0u, 0xA8C14FFEu, 0xD65F03C0u)));
    }

    [Fact]
    public void InitializeClassWrapperWrongReturnDeclines()
    {
        // Same wrapper but it returns x20, not the descriptor.
        Assert.False(Arm64BlockTranslator.IsInitializeClassWrapperShape(Words(
            0xA9BF4FFEu, 0xAA0003F3u, 0x94000004u, 0xF9406E60u,
            0xB5000080u, 0xAA1403E0u, 0xA8C14FFEu, 0xD65F03C0u)));
    }
}
