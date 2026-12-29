using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic vector-immediate and scalar-lane proofs: a MOVI/MVNI
/// immediate defines exact lane words (a nonzero form must never
/// be silently dropped), and a computed scalar float result has
/// provably zero upper lanes while an argument, local, field or
/// call result does not.
/// </summary>
public sealed class Arm64VectorImmediateTests
{
    [Fact]
    public void WordLanesShiftByteImmediate()
    {
        Assert.Equal([0xAB000000u, 0xAB000000u, 0u, 0u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.S, 2, 0xAB, 24, invert: false)!);
        Assert.Equal([0x0000007Fu, 0x0000007Fu, 0x0000007Fu, 0x0000007Fu],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.S, 4, 0x7F, 0, invert: false)!);
    }

    [Fact]
    public void InvertedWordLanesInvertWithinLane()
    {
        Assert.Equal([0xFFFF00FFu, 0xFFFF00FFu, 0u, 0u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.S, 2, 0xFF, 8, invert: true)!);
        Assert.Equal([0xFFFFFFFFu, 0xFFFFFFFFu, 0u, 0u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.H, 4, 0x00, 8, invert: true)!);
    }

    [Fact]
    public void ByteAndHalfLanesRepeat()
    {
        Assert.Equal([0x5A5A5A5Au, 0x5A5A5A5Au, 0u, 0u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.B, 8, 0x5A, 0, invert: false)!);
        Assert.Equal([0x12001200u, 0x12001200u, 0x12001200u, 0x12001200u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.H, 8, 0x12, 8, invert: false)!);
    }

    [Fact]
    public void DoublePatternDuplicatesOrZeroesUpper()
    {
        Assert.Equal([0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.D, 2, -1, 0, invert: false)!);
        Assert.Equal([0u, 0xFFFFFFFFu, 0u, 0u],
            Arm64BlockTranslator.VectorImmediateWords(
                Arm64RegisterVKind.D, 0, unchecked((long)0xFFFFFFFF00000000UL), 0, invert: false)!);
    }

    [Fact]
    public void UncoveredFormsDecline()
    {
        // No byte or 64-bit MVNI form, no non-lane shift, and no
        // immediate wider than a byte in the lane forms.
        Assert.Null(Arm64BlockTranslator.VectorImmediateWords(
            Arm64RegisterVKind.B, 8, 0x5A, 0, invert: true));
        Assert.Null(Arm64BlockTranslator.VectorImmediateWords(
            Arm64RegisterVKind.D, 2, -1, 0, invert: true));
        Assert.Null(Arm64BlockTranslator.VectorImmediateWords(
            Arm64RegisterVKind.S, 2, 0xAB, 7, invert: false));
        Assert.Null(Arm64BlockTranslator.VectorImmediateWords(
            Arm64RegisterVKind.S, 2, 0x1AB, 0, invert: false));
        Assert.Null(Arm64BlockTranslator.VectorImmediateWords(
            Arm64RegisterVKind.S, 3, 0xAB, 0, invert: false));
    }

    [Fact]
    public void ComputedScalarFloatHasZeroUpperLanes()
    {
        var one = new FloatExpr(1, true);
        Assert.True(Arm64BlockTranslator.ScalarFloatUpperZero(one));
        Assert.True(Arm64BlockTranslator.ScalarFloatUpperZero(
            new BinaryExpr(CilOpCodes.Add, one, one, ValueKind.R4)));
        Assert.True(Arm64BlockTranslator.ScalarFloatUpperZero(
            new UnaryExpr(CilOpCodes.Neg, one)));
    }

    [Fact]
    public void MixedJoinScalarPairSpillNeedsPackedArmAndUpperZero()
    {
        var one = new FloatExpr(1, true);
        var computed = new BinaryExpr(CilOpCodes.Add, one, one, ValueKind.R4);
        // Packed arm already spilled + computed scalar: pair
        // (value, 0) is exact.
        Assert.True(Arm64BlockTranslator.ScalarPairSpillProven(
            computed, localUpperZero: false, packedArmSpilled: true));
        // Pure scalar join: converting breaks scalar consumers.
        Assert.False(Arm64BlockTranslator.ScalarPairSpillProven(
            computed, localUpperZero: false, packedArmSpilled: false));
        // Unproven scalar form: lane 1 is unknown, never zero.
        Assert.False(Arm64BlockTranslator.ScalarPairSpillProven(
            new NativeExpr("v0", ValueKind.R4),
            localUpperZero: true, packedArmSpilled: true));
        // A spill local recorded upper-zero carries the proof; an
        // unrecorded local does not.
        var corlib = new ModuleDefinition(
            "Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0).CorLibTypeFactory;
        var local = new LocalExpr(new CilLocalVariable(corlib.Single));
        Assert.True(Arm64BlockTranslator.ScalarPairSpillProven(
            local, localUpperZero: true, packedArmSpilled: true));
        Assert.False(Arm64BlockTranslator.ScalarPairSpillProven(
            local, localUpperZero: false, packedArmSpilled: true));
    }

    [Fact]
    public void UnprovenScalarFormsDeclineUpperZero()
    {
        // A native residue value and a double result carry no
        // scalar-write proof for lane 1.
        Assert.False(Arm64BlockTranslator.ScalarFloatUpperZero(
            new NativeExpr("v0", ValueKind.R4)));
        Assert.False(Arm64BlockTranslator.ScalarFloatUpperZero(
            new FloatExpr(1, false)));
        Assert.False(Arm64BlockTranslator.ScalarFloatUpperZero(
            new ConstExpr(1, ValueKind.I4)));
    }
}
