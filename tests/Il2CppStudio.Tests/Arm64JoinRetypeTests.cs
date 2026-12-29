using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic join-local retype proofs: a null arm beside a typed
/// reference arm proves the reference type for the join local, and
/// only a literal zero store may become ldnull. A nonzero constant
/// or an unproven arm declines, keeping the integer local and its
/// visible residue.
/// </summary>
public sealed class Arm64JoinRetypeTests
{
    private static CorLibTypeFactory Corlib =>
        new ModuleDefinition("Synthetic").CorLibTypeFactory;

    [Fact]
    public void NullOrStringJoin_ProvesString()
    {
        var corlib = Corlib;
        var phi = JoinPhiHelpers.ChooseSlotPhiType(
            [new ConstExpr(0, ValueKind.I8), new StringExpr("value", corlib.String)],
            corlib, null);
        Assert.Equal("System.String", phi?.FullName);
    }

    [Fact]
    public void NonzeroConstantArm_DeclinesReferencePhi()
    {
        var corlib = Corlib;
        var phi = JoinPhiHelpers.ChooseSlotPhiType(
            [new ConstExpr(1, ValueKind.I8), new StringExpr("value", corlib.String)],
            corlib, null);
        Assert.True(phi is null || Expr.KindOf(phi) != ValueKind.Ref);
    }

    [Fact]
    public void ZeroProducers_AreExactlyLiteralZero()
    {
        Assert.True(Arm64BlockTranslator.IsZeroProducer(
            new CilInstruction(CilOpCodes.Ldc_I4_0)));
        Assert.True(Arm64BlockTranslator.IsZeroProducer(
            new CilInstruction(CilOpCodes.Ldc_I8, 0L)));
        Assert.False(Arm64BlockTranslator.IsZeroProducer(
            new CilInstruction(CilOpCodes.Ldc_I8, 1L)));
        Assert.False(Arm64BlockTranslator.IsZeroProducer(
            new CilInstruction(CilOpCodes.Ldnull)));
    }
}
