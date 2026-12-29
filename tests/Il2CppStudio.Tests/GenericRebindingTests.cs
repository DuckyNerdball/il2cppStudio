using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: call-site rebinding for definition-proven generic
/// copies with no self-spec usage, and the hidden MethodInfo marker in an outgoing
/// stack slot. Both gates decline on any unproven or disagreeing evidence instead of
/// fabricating type arguments.
/// </summary>
public class GenericRebindingTests
{
    private static GenericSpecCopyMatcher.RebindSite Site(int spec, int offset = 0) => new(spec, offset);

    [Fact]
    public void Rebind_AllSitesAgreeOnOneSpec()
    {
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(7), Site(7)], addressTaken: false));
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 1)], addressTaken: false));
        // Both positions carrying the same spec does not contradict either offset.
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 2), Site(7, 1)], addressTaken: false));
    }

    [Fact]
    public void Rebind_DeclinesOnDisagreementOrUnprovenSite()
    {
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(8)], addressTaken: false));
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(-1)], addressTaken: false));
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([], addressTaken: false));
        // Return-buffer offset must agree: one site plain, one shifted is not one shape.
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 0), Site(7, 1)], addressTaken: false));
    }

    [Fact]
    public void Rebind_DeclinesWhenAddressTaken()
    {
        // An indirect caller could pass a different instantiation.
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(7)], addressTaken: true));
    }

    [Fact]
    public void LabeledMarker_FindsFreshStackSlotMarkerAndDeclinesStale()
    {
        var mod = new ModuleDefinition("Iter12Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var regs = new RegisterTracker(new CilMethodBody(), mod.CorLibTypeFactory);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var marker = new MarkerExpr(MarkerKind.MethodInfo, 11, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 11));
            // Position 5 lives at [rsp+0x28]; SlotKey(8*5) is that slot's key.
            regs.SetSlot(regs.SlotKey(8L * 5), marker, width: sizeof(long));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out var usage, out var markerPos, out _, out _));
            Assert.Equal(11, usage.Index);
            Assert.Equal(5, markerPos);

            // After a call boundary the slot may hold a previous call's marker.
            regs.ClobberVolatiles([Register.RAX]);
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));

            // A narrower store is not a pointer-sized marker slot.
            regs.SetSlot(regs.SlotKey(8L * 5), marker, width: sizeof(int));
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));

            // The first outgoing stack position is 4; position 8 is not scanned.
            regs.SetSlot(regs.SlotKey(8L * 4), marker, width: sizeof(long));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out markerPos, out _, out _));
            Assert.Equal(4, markerPos);
            regs.ClearSlot(regs.SlotKey(8L * 4));
            regs.SetSlot(regs.SlotKey(8L * 8), marker, width: sizeof(long));
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void HiddenMethodInfoArg_StackPositionRequiresFreshPointerSlot()
    {
        var mod = new ModuleDefinition("HiddenMarkerSynthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var regs = new RegisterTracker(new CilMethodBody(), mod.CorLibTypeFactory);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var marker = new MarkerExpr(MarkerKind.MethodInfo, 11, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 11));
            // Receiver plus three parameters put the hidden argument at
            // position 4, the first outgoing stack slot.
            regs.SetSlot(regs.SlotKey(8L * 4), marker, width: sizeof(long));
            Assert.True(CallDispatcher.TryReadHiddenMethodInfoArg(regs, 4, out var arg));
            Assert.Same(marker, arg);
            // Past the scan bound declines even with a fresh slot.
            regs.SetSlot(regs.SlotKey(8L * 8), marker, width: sizeof(long));
            Assert.False(CallDispatcher.TryReadHiddenMethodInfoArg(regs, 8, out _));
            // A narrower store is not a pointer-sized marker slot.
            regs.SetSlot(regs.SlotKey(8L * 5), marker, width: sizeof(int));
            Assert.False(CallDispatcher.TryReadHiddenMethodInfoArg(regs, 5, out _));
            // After a call boundary the slot may hold a previous call's marker.
            regs.ClobberVolatiles([Register.RAX]);
            Assert.False(CallDispatcher.TryReadHiddenMethodInfoArg(regs, 4, out _));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void HiddenMarkerArguments_RequireExactTypesOrKindConstants()
    {
        var mod = new ModuleDefinition("HiddenMarkerArgsSynthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        var parameters = new[] { f.String, f.Int32, f.Object };

        // Exact reference types plus an integer constant for the value lane.
        Assert.True(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new StringExpr("label", f.String), new ConstExpr(11, ValueKind.I4),
             new StringExpr("payload", f.Object)]));
        // A reference of the wrong exact type does not prove the lane.
        Assert.False(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new StringExpr("label", f.Object), new ConstExpr(11, ValueKind.I4),
             new StringExpr("payload", f.Object)]));
        // A null constant matches any reference lane, so it proves none.
        Assert.False(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new ConstExpr(0, ValueKind.I8), new ConstExpr(11, ValueKind.I4),
             new StringExpr("payload", f.Object)]));
        // An unfolded constant sum still proves the integer lane.
        Assert.True(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new StringExpr("label", f.String),
             new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Add, new ConstExpr(4, ValueKind.I4),
                 new ConstExpr(7, ValueKind.I4), ValueKind.I4),
             new StringExpr("payload", f.Object)]));
        // A constant of the wrong native kind declines.
        Assert.False(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new StringExpr("label", f.String), new ConstExpr(11, ValueKind.I8),
             new StringExpr("payload", f.Object)]));
        // Missing or by-reference evidence declines.
        Assert.False(CallDispatcher.HiddenMarkerArgumentsMatch(parameters,
            [new StringExpr("label", f.String), null, new StringExpr("payload", f.Object)]));
        Assert.False(CallDispatcher.HiddenMarkerArgumentsMatch(
            [f.Int32.MakeByReferenceType()], [new ConstExpr(11, ValueKind.I4)]));
    }
}
