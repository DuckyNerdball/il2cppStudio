using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Bounded struct copy identity legs: only the byte-copy names are
/// candidates, and the copied size must equal the proven struct size
/// exactly. A shorter copy is a partial field write and a longer one
/// overruns the place; both stay residue.
/// </summary>
public sealed class Arm64StructCopyTests
{
    [Fact]
    public void OnlyByteCopyNamesAreCandidates()
    {
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memcpy"));
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memmove"));
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memset"));
        Assert.False(Arm64BlockTranslator.IsStructCopyName("memcmp"));
        Assert.False(Arm64BlockTranslator.IsStructCopyName("strcpy"));
    }

    [Fact]
    public void ScaledIndexUnwrapsWideningConversions()
    {
        var module = new ModuleDefinition("ScaledIndex", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var index = new LocalExpr(new CilLocalVariable(corlib.Int32));
        // (long)i * (long)108: the widening conversions the native
        // multiply carries are not part of the index identity.
        var scaled = new BinaryExpr(CilOpCodes.Mul,
            new ConvExpr(index, corlib.Int64),
            new ConvExpr(new ConstExpr(108, ValueKind.I4), corlib.Int64),
            ValueKind.I8);
        Assert.Same(index, Arm64BlockTranslator.ScaledElementIndex(scaled, 108));
        // A neighbouring stride proves a different element size.
        Assert.Null(Arm64BlockTranslator.ScaledElementIndex(scaled, 80));
        // An unscaled offset is not an index proof.
        Assert.Null(Arm64BlockTranslator.ScaledElementIndex(index, 108));
        // A constant offset must land exactly on an element.
        var constant = Assert.IsType<ConstExpr>(
            Arm64BlockTranslator.ScaledElementIndex(new ConstExpr(216, ValueKind.I8), 108));
        Assert.Equal(2, constant.Value);
        Assert.Null(Arm64BlockTranslator.ScaledElementIndex(new ConstExpr(200, ValueKind.I8), 108));
    }

    [Fact]
    public void CopySizeMustEqualProvenStructSize()
    {
        Assert.True(Arm64BlockTranslator.IsExactStructCopySize(24, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(16, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(32, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(0, 0));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(-8, 24));
    }

    [Fact]
    public void DynamicBufferFormIsStackMinusAlignedKlassSize()
    {
        var module = new ModuleDefinition("DynamicBuffer", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var size = new LocalExpr(new CilLocalVariable(corlib.Int64));
        // sp - ((size + 15) & mask): the aligned dynamic stack
        // buffer a generic copy is sized by.
        var buffer = new BinaryExpr(CilOpCodes.Sub,
            new StackAddrPlaceholder(64),
            new BinaryExpr(CilOpCodes.And,
                new BinaryExpr(CilOpCodes.Add, size,
                    new ConstExpr(15, ValueKind.I8), ValueKind.I8),
                new ConstExpr(-16, ValueKind.I8), ValueKind.I8),
            ValueKind.I8);
        Assert.Equal("64:local", Arm64BlockTranslator.DynamicBufferKey(buffer));
        // A fixed-size stack slot is not a dynamic buffer.
        Assert.Null(Arm64BlockTranslator.DynamicBufferKey(new StackAddrPlaceholder(64)));
        // An unaligned size form proves no buffer identity.
        var unaligned = new BinaryExpr(CilOpCodes.Sub,
            new StackAddrPlaceholder(64), size, ValueKind.I8);
        Assert.Null(Arm64BlockTranslator.DynamicBufferKey(unaligned));
    }

    [Fact]
    public void DynamicBufferKeySeparatesSizeMarkerIdentity()
    {
        BinaryExpr Buffer(Expr size) => new(CilOpCodes.Sub,
            new StackAddrPlaceholder(64),
            new BinaryExpr(CilOpCodes.And,
                new BinaryExpr(CilOpCodes.Add, size,
                    new ConstExpr(15, ValueKind.I8), ValueKind.I8),
                new ConstExpr(-16, ValueKind.I8), ValueKind.I8),
            ValueKind.I8);
        var first = new MarkerExpr(MarkerKind.StackSlotSize, -1, "size",
            usage: new Il2CppStudio.Core.Registration.MetadataUsage(
                0, Il2CppStudio.Core.Registration.MetadataUsageKind.TypeInfo, 11));
        var second = new MarkerExpr(MarkerKind.StackSlotSize, -1, "size",
            usage: new Il2CppStudio.Core.Registration.MetadataUsage(
                0, Il2CppStudio.Core.Registration.MetadataUsageKind.TypeInfo, 12));
        // Same stack slot, different sized type: different buffers.
        Assert.NotEqual(
            Arm64BlockTranslator.DynamicBufferKey(Buffer(first)),
            Arm64BlockTranslator.DynamicBufferKey(Buffer(second)));
        Assert.Equal(
            Arm64BlockTranslator.DynamicBufferKey(Buffer(first)),
            Arm64BlockTranslator.DynamicBufferKey(Buffer(first)));
        Assert.Same(first, Arm64BlockTranslator.DynamicBufferSizeLike(Buffer(first)));
    }

    [Fact]
    public void GenericParameterIdentityUnwrapsByReference()
    {
        var param = new GenericParameterSignature(GenericParameterType.Type, 0);
        Assert.Same(param, Arm64BlockTranslator.GenericParamOf(param));
        Assert.Same(param, Arm64BlockTranslator.GenericParamOf(
            new ByReferenceTypeSignature(param)));
        var module = new ModuleDefinition("GenericParam", KnownCorLibs.SystemRuntime_v8_0_0_0);
        Assert.Null(Arm64BlockTranslator.GenericParamOf(module.CorLibTypeFactory.Int64));
        Assert.Null(Arm64BlockTranslator.GenericParamOf(null));
    }
}
