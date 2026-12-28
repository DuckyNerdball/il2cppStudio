using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// A stack slot already bound to a typed local has a proven address
/// value: consumers demanding the address as an integer get the
/// local's address (plus the exact interior offset), never native
/// residue. An unbound slot keeps the placeholder form.
/// </summary>
public sealed class Arm64BoundStackAddressTests
{
    private static (CilMethodBody Body, EmitContext Ctx, CilLocalVariable Local) Setup()
    {
        var module = new ModuleDefinition("BoundStackAddress", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var local = new CilLocalVariable(module.CorLibTypeFactory.Int64);
        body.LocalVariables.Add(local);
        var ctx = new EmitContext(body.Instructions, module,
            StubAssemblyBuilder.CreateIntrinsics(module));
        return (body, ctx, local);
    }

    [Fact]
    public void ExactBoundAddress_EmitsLocalAddress()
    {
        var (body, ctx, local) = Setup();
        new BoundStackAddressExpr(local, 0).Emit(ctx);
        Assert.Equal(
            [CilCode.Ldloca, CilCode.Conv_I],
            body.Instructions.Select(i => i.OpCode.Code).ToArray());
        Assert.Same(local, body.Instructions[0].Operand);
    }

    [Fact]
    public void InteriorBoundAddress_EmitsLocalAddressPlusOffset()
    {
        var (body, ctx, local) = Setup();
        new BoundStackAddressExpr(local, 8).Emit(ctx);
        Assert.Equal(
            [CilCode.Ldloca, CilCode.Ldc_I8, CilCode.Add, CilCode.Conv_I],
            body.Instructions.Select(i => i.OpCode.Code).ToArray());
        Assert.Equal(8L, body.Instructions[1].Operand);
    }

    [Fact]
    public void BoundAddressIntoInt32Slot_TruncatesTheAddress()
    {
        var (body, ctx, local) = Setup();
        Expr.EmitAs(ctx, new BoundStackAddressExpr(local, 0),
            ctx.Module.CorLibTypeFactory.Int32);
        Assert.Equal(
            [CilCode.Ldloca, CilCode.Conv_I, CilCode.Conv_I4],
            body.Instructions.Select(i => i.OpCode.Code).ToArray());
    }

    [Fact]
    public void UnboundSlot_StaysNativeResidue()
    {
        var (body, ctx, _) = Setup();
        new StackAddrPlaceholder(0x20).Emit(ctx);
        Assert.Equal(
            [CilCode.Ldstr, CilCode.Call, CilCode.Conv_I],
            body.Instructions.Select(i => i.OpCode.Code).ToArray());
    }

    [Theory]
    [InlineData(8, new long[] { 0 })]
    [InlineData(8, new long[] { 0, 16, -8, 64 })]
    [InlineData(4, new long[] { 0, 8 })]
    [InlineData(40, new long[] { 0, 48 })]
    public void IsolatedSlotContent_Binds(int size, long[] offsets)
    {
        Assert.True(Arm64BlockTranslator.IsIsolatedSlotContent(size, offsets));
    }

    [Theory]
    // Argument-buffer head: a second lane immediately after the first.
    [InlineData(8, new long[] { 0, 8 })]
    // Lane inside the value.
    [InlineData(8, new long[] { 0, 4 })]
    [InlineData(40, new long[] { 0, 4, 8, 12 })]
    // Lane close enough before to overlap the head.
    [InlineData(8, new long[] { 0, -4 })]
    [InlineData(0, new long[] { 0 })]
    [InlineData(128, new long[] { 0 })]
    public void AggregateOrOverlappingSlotContent_Declines(int size, long[] offsets)
    {
        Assert.False(Arm64BlockTranslator.IsIsolatedSlotContent(size, offsets));
    }
}
