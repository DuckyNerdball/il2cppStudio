using Iced.Intel;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Evidence;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Shared-evidence batches 0-3: fact schema, shape-aware place (batch 1),
/// call/dispatch (batch 2) and helper-cascade (batch 3) shadow predictions with
/// proof obligations, the decision differ, and x64 fact production over
/// synthetic instruction bytes. Shadow mode must never change behaviour, so
/// these tests pin the vocabulary and the decline discipline, not emission.
/// </summary>
[Collection(EnvironmentSwitchCollection.Name)]
public sealed class EvidenceShadowTests
{
    private static List<Instruction> Decode(params byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < 0x1000UL + (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }
        return instructions;
    }

    [Fact]
    public void GraphAssignsDenseIdsAndTracksCoverage()
    {
        var graph = new EvidenceGraph();
        var value = graph.AddValue(new FactProvenance(0, 0x1000), 8, ValueDefinitionKind.Parameter);
        var place = graph.AddPlace(new FactProvenance(1, 0x1004), value.Id, 0x20, 8, PlaceAccessKind.Load);
        Assert.Equal(0, value.Id);
        Assert.Equal(0, place.Id);
        Assert.Equal(2, graph.FactCount);
        Assert.Equal(2, graph.CoveredInstructionCount(4));
    }

    [Fact]
    public void ResolverDeclinesPlaceWithoutProvenBaseOrWidth()
    {
        var graph = new EvidenceGraph();
        graph.AddPlace(new FactProvenance(0, 0x1000), null, 0, 0, PlaceAccessKind.Load);
        var decisions = EvidenceResolver.Predict(graph);
        var decision = Assert.Single(decisions);
        Assert.Equal("declined:unknown", decision.Outcome);
        var obligation = Assert.Single(graph.Obligations);
        Assert.False(obligation.IsSatisfied);
        Assert.Contains("width-exact", obligation.LegsMissing);
        Assert.Contains("base-proven", obligation.LegsMissing);
    }

    [Fact]
    public void ResolverDeclinesCallsByShapeWithoutIdentityLegs()
    {
        var graph = new EvidenceGraph();
        graph.AddCall(new FactProvenance(0, 0x1000), CallTargetEvidenceKind.DirectAddress, 0x2000);
        graph.AddCall(new FactProvenance(1, 0x1005), CallTargetEvidenceKind.VTableSlot);
        var decisions = EvidenceResolver.Predict(graph);
        // No call identity is provable from facts alone: a direct address
        // still needs the metadata map, a slot still needs receiver type
        // and slot identity. Both decline, by shape, legs named.
        Assert.Equal("unresolved:direct", decisions[0].Outcome);
        Assert.Equal("unresolved:vtable-slot", decisions[1].Outcome);
        Assert.Contains("direct-target", graph.Obligations[0].LegsPresent);
        Assert.Contains("target-identity", graph.Obligations[0].LegsMissing);
        Assert.Contains("receiver-type", graph.Obligations[1].LegsMissing);
        Assert.Contains("slot-identity", graph.Obligations[1].LegsMissing);
        // An unstated slot offset and base are missing legs too, not assumed.
        Assert.Contains("slot-offset", graph.Obligations[1].LegsMissing);
        Assert.Contains("base-value", graph.Obligations[1].LegsMissing);
    }

    [Fact]
    public void ResolverPredictsNullGuardElidedAndValueGuardEmitted()
    {
        var graph = new EvidenceGraph();
        graph.AddGuard(new FactProvenance(0, 0x1000), GuardCompareKind.NullTest, true, 0x1010);
        graph.AddGuard(new FactProvenance(1, 0x1002), GuardCompareKind.ValueCompare, true, 0x1020);
        var decisions = EvidenceResolver.Predict(graph);
        Assert.Equal(EvidenceOutcomes.Elided, decisions[0].Outcome);
        Assert.Equal(EvidenceOutcomes.Emitted, decisions[1].Outcome);
    }

    [Fact]
    public void DifferCountsAgreementsAndGenericDisagreementPairs()
    {
        var shadow = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, "unresolved:direct"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, "unresolved:vtable-slot"),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 2, "declined:value"),
        };
        var current = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, "unresolved:direct"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, "resolved:vtable-slot"),
            new EvidenceDecision(EvidenceDecisionKind.GuardDisposition, 3, EvidenceOutcomes.Elided),
        };
        var counts = EvidenceDiffer.Compare(shadow, current);
        var calls = counts.Single(c => c.Kind == EvidenceDecisionKind.CallResolution);
        Assert.Equal(1, calls.Agreed);
        Assert.Equal(1, calls.Disagreements["unresolved:vtable-slot vs resolved:vtable-slot"]);
        var places = counts.Single(c => c.Kind == EvidenceDecisionKind.PlaceBinding);
        Assert.Equal(1, places.Disagreements["declined:value vs no-current-decision"]);
        var guards = counts.Single(c => c.Kind == EvidenceDecisionKind.GuardDisposition);
        Assert.Equal(1, guards.Disagreements["no-fact vs elided"]);
    }

    [Fact]
    public void X64CollectorStatesPlacesCallsAndGuardsFromSyntheticBytes()
    {
        // mov rax,[rcx+0x20]; test rax,rax; je +2; call +0; mov [rcx+0x10],rax; ret
        var instructions = Decode(
            0x48, 0x8B, 0x41, 0x20,
            0x48, 0x85, 0xC0,
            0x74, 0x02,
            0xE8, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x89, 0x41, 0x10,
            0xC3);
        var graph = X64ShadowEvidence.Build(instructions);

        var load = Assert.Single(graph.Places, p => p.Access == PlaceAccessKind.Load);
        Assert.Equal(0x20, load.Offset);
        Assert.Equal(8, load.WidthBytes);
        var store = Assert.Single(graph.Places, p => p.Access == PlaceAccessKind.Store);
        Assert.Equal(0x10, store.Offset);

        var guard = Assert.Single(graph.Guards);
        Assert.Equal(GuardCompareKind.NullTest, guard.Compare);
        Assert.True(guard.BranchWhenTrue);

        var call = Assert.Single(graph.Calls);
        Assert.Equal(CallTargetEvidenceKind.DirectAddress, call.TargetKind);
        Assert.NotNull(call.ResultValueId);
    }

    [Fact]
    public void X64CollectorStatesIndirectSlotCallAndLedgerObligations()
    {
        // mov rax,[rcx]; call [rax+0x18]; ret
        var instructions = Decode(0x48, 0x8B, 0x01, 0xFF, 0x50, 0x18, 0xC3);
        var ledger = LedgerBuilder.Build(null, instructions.Count,
        [
            new LedgerEntry(LedgerDisposition.BoilerplateElided, 1,
                ProofRuleId: LedgerProofRules.RuntimeGuard),
            new LedgerEntry(LedgerDisposition.Reconstructed, instructions.Count - 1),
        ]);
        var graph = X64ShadowEvidence.Build(instructions,
            [(RegionKind.Catch, 2, instructions.Count)], ledger);

        var call = Assert.Single(graph.Calls);
        Assert.Equal(CallTargetEvidenceKind.VTableSlot, call.TargetKind);
        Assert.Equal(0x18, call.SlotOffset);
        Assert.NotNull(call.BaseValueId);
        var region = Assert.Single(graph.Regions);
        Assert.Equal(RegionKind.Catch, region.Kind);
        Assert.Contains(graph.Obligations,
            o => o.Decision == $"ledger:{LedgerProofRules.RuntimeGuard}" && o.IsSatisfied);
    }

    [Fact]
    public void ShadowObservationAggregatesWithoutThrowing()
    {
        var before = EvidenceShadow.Snapshot();
        var instructions = Decode(0x48, 0x8B, 0x41, 0x20, 0xC3);
        var prevEnable = EnvSwitches.GetValue(EnvSwitches.EvidenceShadow);
        var prevNo = EnvSwitches.GetValue(EnvSwitches.NoEvidenceShadow);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, "1");
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, null);
            Assert.True(EvidenceShadow.Enabled);
            EvidenceShadow.Observe(instructions.Count,
                () => X64ShadowEvidence.Build(instructions),
                [new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 0, "bound:value")],
                ledgerAccountedInstructions: instructions.Count);
            var after = EvidenceShadow.Snapshot();
            Assert.Equal(before.Methods + 1, after.Methods);
            Assert.True(after.Facts > before.Facts);
            Assert.Equal(before.ShadowFailures, after.ShadowFailures);
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, prevEnable);
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, prevNo);
        }
    }

    [Fact]
    public void ShadowDisabledByDefault_AndObserveIsNoOp()
    {
        var prevEnable = EnvSwitches.GetValue(EnvSwitches.EvidenceShadow);
        var prevNo = EnvSwitches.GetValue(EnvSwitches.NoEvidenceShadow);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, null);
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, null);
            Assert.False(EvidenceShadow.Enabled);
            var before = EvidenceShadow.Snapshot();
            var instructions = Decode(0x48, 0x8B, 0x41, 0x20, 0xC3);
            EvidenceShadow.Observe(instructions.Count,
                () => throw new InvalidOperationException("buildGraph must not run when shadow is disabled"),
                [new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 0, "bound:value")],
                ledgerAccountedInstructions: instructions.Count);
            var after = EvidenceShadow.Snapshot();
            Assert.Equal(before.Methods, after.Methods);
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, prevEnable);
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, prevNo);
        }
    }

    [Fact]
    public void ResolverBindsFramePlaceFromFactsAlone()
    {
        var graph = new EvidenceGraph();
        var frame = graph.AddValue(new FactProvenance(0, 0x1000), 8, ValueDefinitionKind.Parameter);
        graph.AddPlace(new FactProvenance(0, 0x1000), frame.Id, 0x20, 8,
            PlaceAccessKind.Load, baseKind: PlaceBaseKind.Frame);
        var decision = Assert.Single(EvidenceResolver.Predict(graph));
        Assert.Equal("bound:frame", decision.Outcome);
        Assert.True(Assert.Single(graph.Obligations).IsSatisfied);
    }

    [Fact]
    public void ResolverDeclinesValuePlaceWithoutMemberBinding()
    {
        var graph = new EvidenceGraph();
        var receiver = graph.AddValue(new FactProvenance(0, 0x1000), 8, ValueDefinitionKind.Parameter);
        graph.AddPlace(new FactProvenance(0, 0x1000), receiver.Id, 0x20, 8,
            PlaceAccessKind.Load, baseKind: PlaceBaseKind.Value);
        var decision = Assert.Single(EvidenceResolver.Predict(graph));
        Assert.Equal("declined:value", decision.Outcome);
        var obligation = Assert.Single(graph.Obligations);
        Assert.Contains("base-proven", obligation.LegsPresent);
        Assert.Contains("member-binding", obligation.LegsMissing);
    }

    [Fact]
    public void ResolverDeclinesIndexedAndGlobalPlacesWithNamedLegs()
    {
        var graph = new EvidenceGraph();
        var array = graph.AddValue(new FactProvenance(0, 0x1000), 8, ValueDefinitionKind.Parameter);
        var index = graph.AddValue(new FactProvenance(0, 0x1000), 8, ValueDefinitionKind.Parameter);
        graph.AddPlace(new FactProvenance(0, 0x1000), array.Id, 0x20, 8,
            PlaceAccessKind.Load, baseKind: PlaceBaseKind.Value,
            indexValueId: index.Id, indexScale: 8, hasIndex: true);
        graph.AddPlace(new FactProvenance(1, 0x1008), null, 0, 8,
            PlaceAccessKind.Load, absoluteAddress: 0x3000,
            baseKind: PlaceBaseKind.InstructionPointer);
        graph.AddPlace(new FactProvenance(2, 0x1010), null, 0, 8,
            PlaceAccessKind.Load, absoluteAddress: 0x4000,
            baseKind: PlaceBaseKind.Absolute);
        // Indexed with an unproven index declines on that leg too.
        graph.AddPlace(new FactProvenance(3, 0x1018), array.Id, 0, 4,
            PlaceAccessKind.Load, baseKind: PlaceBaseKind.Value,
            indexScale: 4, hasIndex: true);

        var decisions = EvidenceResolver.Predict(graph);
        Assert.Equal("declined:indexed", decisions[0].Outcome);
        Assert.Equal("declined:instruction-pointer", decisions[1].Outcome);
        Assert.Equal("declined:absolute", decisions[2].Outcome);
        Assert.Equal("declined:indexed", decisions[3].Outcome);
        Assert.Contains("element-binding", graph.Obligations[0].LegsMissing);
        Assert.Contains("index-proven", graph.Obligations[0].LegsPresent);
        Assert.Contains("global-binding", graph.Obligations[1].LegsMissing);
        Assert.Contains("global-binding", graph.Obligations[2].LegsMissing);
        Assert.Contains("index-proven", graph.Obligations[3].LegsMissing);
    }

    [Fact]
    public void DifferCountsPlaceAgreementsByShapeOutcome()
    {
        var shadow = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 0, "bound:frame"),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 1, "declined:value"),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 2, "declined:indexed"),
        };
        var current = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 0, "bound:frame"),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 1, "bound:value"),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 2, "declined:indexed"),
        };
        var places = EvidenceDiffer.Compare(shadow, current)
            .Single(c => c.Kind == EvidenceDecisionKind.PlaceBinding);
        Assert.Equal(2, places.Agreed);
        Assert.Equal(1, places.Agreements!["bound:frame"]);
        Assert.Equal(1, places.Agreements!["declined:indexed"]);
        Assert.Equal(1, places.Disagreements["declined:value vs bound:value"]);
    }

    [Fact]
    public void X64CollectorStatesPlaceShapesFromSyntheticBytes()
    {
        // mov rax,[rsp+0x20]; mov rax,[rcx+rdx*8+0x20]; mov rax,[rip+0];
        // lea rax,[rsp+0x20]; ret
        var instructions = Decode(
            0x48, 0x8B, 0x44, 0x24, 0x20,
            0x48, 0x8B, 0x44, 0xD1, 0x20,
            0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x8D, 0x44, 0x24, 0x20,
            0xC3);
        var graph = X64ShadowEvidence.Build(instructions);
        Assert.Equal(4, graph.Places.Count);
        // Address-of states the produced address width, not an encoding width.
        Assert.Equal(PlaceAccessKind.AddressOf, graph.Places[3].Access);
        Assert.Equal(8, graph.Places[3].WidthBytes);

        Assert.Equal(PlaceBaseKind.Frame, graph.Places[0].BaseKind);
        Assert.Equal("frame", EvidenceResolver.PlaceShape(graph.Places[0]));

        Assert.Equal(PlaceBaseKind.Value, graph.Places[1].BaseKind);
        Assert.True(graph.Places[1].HasIndex);
        Assert.Equal(8, graph.Places[1].IndexScale);
        Assert.NotNull(graph.Places[1].IndexValueId);
        Assert.Equal("indexed", EvidenceResolver.PlaceShape(graph.Places[1]));

        Assert.Equal(PlaceBaseKind.InstructionPointer, graph.Places[2].BaseKind);
        Assert.NotNull(graph.Places[2].AbsoluteAddress);
        Assert.Equal("instruction-pointer", EvidenceResolver.PlaceShape(graph.Places[2]));

        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.PlaceBinding).ToList();
        Assert.Equal("bound:frame", decisions[0].Outcome);
        Assert.Equal("declined:indexed", decisions[1].Outcome);
        Assert.Equal("declined:instruction-pointer", decisions[2].Outcome);
        Assert.Equal("bound:frame", decisions[3].Outcome);
    }

    [Fact]
    public void ResolverDeclinesGlobalFrameIndexedAndRegisterCallsWithNamedLegs()
    {
        var graph = new EvidenceGraph();
        var baseValue = graph.AddValue(new FactProvenance(0, 0x1000), 8,
            ValueDefinitionKind.Parameter);
        var index = graph.AddValue(new FactProvenance(0, 0x1000), 8,
            ValueDefinitionKind.Parameter);
        graph.AddCall(new FactProvenance(0, 0x1000), CallTargetEvidenceKind.GlobalSlot, 0x3000);
        graph.AddCall(new FactProvenance(1, 0x1006), CallTargetEvidenceKind.FrameSlot,
            slotOffset: 0x20);
        graph.AddCall(new FactProvenance(2, 0x100c), CallTargetEvidenceKind.IndexedSlot,
            slotOffset: 0x10, baseValueId: baseValue.Id, indexValueId: index.Id);
        graph.AddCall(new FactProvenance(3, 0x1012), CallTargetEvidenceKind.Indirect,
            targetValueId: baseValue.Id);
        graph.AddCall(new FactProvenance(4, 0x1014), CallTargetEvidenceKind.Unknown);

        var decisions = EvidenceResolver.Predict(graph);
        Assert.Equal("unresolved:global-slot", decisions[0].Outcome);
        Assert.Equal("unresolved:frame-slot", decisions[1].Outcome);
        Assert.Equal("unresolved:indexed-slot", decisions[2].Outcome);
        Assert.Equal("unresolved:register", decisions[3].Outcome);
        Assert.Equal("unresolved:unknown", decisions[4].Outcome);
        Assert.Contains("global-address", graph.Obligations[0].LegsPresent);
        Assert.Contains("target-identity", graph.Obligations[0].LegsMissing);
        Assert.Contains("spilled-target-identity", graph.Obligations[1].LegsMissing);
        Assert.Contains("index-value", graph.Obligations[2].LegsPresent);
        Assert.Contains("target-identity", graph.Obligations[2].LegsMissing);
        Assert.Contains("target-value", graph.Obligations[3].LegsPresent);
        Assert.Contains("target-shape", graph.Obligations[4].LegsMissing);
        Assert.All(graph.Obligations, o => Assert.False(o.IsSatisfied));
    }

    [Fact]
    public void DifferCountsCallAgreementsByShapeOutcome()
    {
        var shadow = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, "unresolved:direct"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, "unresolved:vtable-slot"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 2, "unresolved:global-slot"),
        };
        var current = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, "resolved:direct"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, "unresolved:vtable-slot"),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 2, "elided:global-slot"),
        };
        var calls = EvidenceDiffer.Compare(shadow, current)
            .Single(c => c.Kind == EvidenceDecisionKind.CallResolution);
        Assert.Equal(1, calls.Agreed);
        Assert.Equal(1, calls.Agreements!["unresolved:vtable-slot"]);
        Assert.Equal(1, calls.Disagreements["unresolved:direct vs resolved:direct"]);
        Assert.Equal(1, calls.Disagreements["unresolved:global-slot vs elided:global-slot"]);
    }

    [Fact]
    public void X64CollectorStatesCallShapesFromSyntheticBytes()
    {
        // call rax; call [rip+0]; call [rsp+0x20]; call [rcx+rdx*8+0x10];
        // call [rcx+0x18]; ret
        var instructions = Decode(
            0xFF, 0xD0,
            0xFF, 0x15, 0x00, 0x00, 0x00, 0x00,
            0xFF, 0x54, 0x24, 0x20,
            0xFF, 0x54, 0xD1, 0x10,
            0xFF, 0x51, 0x18,
            0xC3);
        var graph = X64ShadowEvidence.Build(instructions);
        Assert.Equal(5, graph.Calls.Count);

        Assert.Equal(CallTargetEvidenceKind.Indirect, graph.Calls[0].TargetKind);
        Assert.Equal("register", EvidenceResolver.CallShape(graph.Calls[0]));
        // RAX holds no proven value at entry, so the target value is unstated.
        Assert.Null(graph.Calls[0].TargetValueId);
        // Argument positions state the entry parameter values.
        Assert.NotNull(graph.Calls[0].ArgumentValueIds);
        Assert.Equal(4, graph.Calls[0].ArgumentValueIds!.Count);
        Assert.All(graph.Calls[0].ArgumentValueIds!, id => Assert.True(id >= 0));

        Assert.Equal(CallTargetEvidenceKind.GlobalSlot, graph.Calls[1].TargetKind);
        Assert.NotNull(graph.Calls[1].TargetAddress);
        // Caller-saved argument registers are clobbered by the first call.
        Assert.All(graph.Calls[1].ArgumentValueIds!, id => Assert.Equal(-1, id));

        Assert.Equal(CallTargetEvidenceKind.FrameSlot, graph.Calls[2].TargetKind);
        Assert.Equal(0x20, graph.Calls[2].SlotOffset);

        Assert.Equal(CallTargetEvidenceKind.IndexedSlot, graph.Calls[3].TargetKind);
        Assert.Equal(0x10, graph.Calls[3].SlotOffset);

        Assert.Equal(CallTargetEvidenceKind.VTableSlot, graph.Calls[4].TargetKind);
        Assert.Equal(0x18, graph.Calls[4].SlotOffset);

        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.CallResolution).ToList();
        Assert.Equal(
            ["unresolved:register", "unresolved:global-slot", "unresolved:frame-slot",
             "unresolved:indexed-slot", "unresolved:vtable-slot"],
            decisions.Select(d => d.Outcome).ToList());
    }

    [Fact]
    public void X64CollectorStatesArgumentValuesInStatedAbiOrder()
    {
        // call +0; ret — with a two-register argument order stated, argument
        // positions follow it instead of the default order.
        var instructions = Decode(0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3);
        var graph = X64ShadowEvidence.Build(instructions,
            argumentRegisters: [Register.RDI, Register.RSI]);
        var call = Assert.Single(graph.Calls);
        Assert.Equal(CallTargetEvidenceKind.DirectAddress, call.TargetKind);
        Assert.NotNull(call.TargetAddress);
        Assert.Equal(2, call.ArgumentValueIds!.Count);
        Assert.All(call.ArgumentValueIds, id => Assert.True(id >= 0));
        // Distinct entry values per position, in the stated order.
        Assert.NotEqual(call.ArgumentValueIds[0], call.ArgumentValueIds[1]);
    }

    private static HelperFact Helper(int ordinal, int sites) =>
        new(-1, new FactProvenance(ordinal, 0x1000 + (ulong)ordinal * 0x10), sites);

    [Fact]
    public void HelperCascadeIdentifiesAnchorAndSignatureRolesByShape()
    {
        var graph = new EvidenceGraph();
        graph.AddHelper(Helper(0, 40) with { AnchorRole = "ObjectNew" });
        graph.AddHelper(Helper(1, 12) with { SignatureRole = "Cast" });
        graph.AddHelper(Helper(2, 12) with { SignatureAmbiguous = true });
        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.HelperRole).ToList();
        Assert.Equal("identified:ObjectNew:anchor", decisions[0].Outcome);
        Assert.Equal("identified:Cast:signature", decisions[1].Outcome);
        // Two signature roles matched: ambiguous decline, never a guess.
        Assert.Equal("declined:ambiguous:signature", decisions[2].Outcome);
        Assert.True(graph.Obligations[0].IsSatisfied);
        Assert.Contains("signature-role", graph.Obligations[2].LegsMissing);
        // Dense ids are assigned on append, whatever the producer stated.
        Assert.Equal([0, 1, 2], graph.Helpers.Select(h => h.Id).ToList());
    }

    [Fact]
    public void HelperCascadeSeedsSingletonKindsAndDeclinesWithoutMargin()
    {
        var graph = new EvidenceGraph();
        // Allocator pattern at scale, veto-clean, several times the runner-up.
        graph.AddHelper(Helper(0, 100) with
        {
            AllocatorPatternSites = 90, Arg0TypeInfoSites = 95, ResultUsedSites = 98,
        });
        graph.AddHelper(Helper(1, 20) with
        {
            AllocatorPatternSites = 10, Arg0TypeInfoSites = 18, ResultUsedSites = 19,
        });
        // Guard thrower: guard pattern is nearly every site, result ignored.
        graph.AddHelper(Helper(2, 200) with
        {
            GuardNullPatternSites = 190, TrapFollowedSites = 195,
        });
        // Metadata initialisation multi-accepts by slot-address purity.
        graph.AddHelper(Helper(3, 50) with { SlotAddressPatternSites = 48 });
        graph.AddHelper(Helper(4, 30) with { SlotAddressPatternSites = 29 });
        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.HelperRole).ToList();
        Assert.Equal("identified:ObjectNew:use-pattern", decisions[0].Outcome);
        // The runner-up carries the pattern but not the singleton margin.
        Assert.Equal("declined:insufficient-evidence:use-pattern", decisions[1].Outcome);
        Assert.Equal("identified:ThrowHelper:use-pattern", decisions[2].Outcome);
        Assert.Equal("identified:MetadataInit:use-pattern", decisions[3].Outcome);
        Assert.Equal("identified:MetadataInit:use-pattern", decisions[4].Outcome);
        var seeding = graph.Obligations
            .Where(o => o.Decision == "HelperRole:ObjectNew").ToList();
        Assert.True(seeding[0].IsSatisfied);
        Assert.Contains("singleton-margin", seeding[1].LegsMissing);
    }

    [Fact]
    public void HelperCascadeVetoesContradictedSeedingCandidates()
    {
        var graph = new EvidenceGraph();
        // Allocator pattern, but a type-info second argument is the cast/box
        // shape: vetoed before margin is even considered.
        graph.AddHelper(Helper(0, 100) with
        {
            AllocatorPatternSites = 90, Arg0TypeInfoSites = 95,
            Arg1TypeInfoSites = 90, ResultUsedSites = 98,
        });
        // Guard pattern, but the result is used: not a thrower.
        graph.AddHelper(Helper(1, 200) with
        {
            GuardBoundsPatternSites = 190, ResultUsedSites = 190,
        });
        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.HelperRole).ToList();
        Assert.All(decisions, d => Assert.StartsWith("declined:", d.Outcome));
        Assert.Contains("veto-clear", graph.Obligations[0].LegsMissing);
    }

    [Fact]
    public void HelperCascadeDeclinesTraitAndChainProofWithoutRoleLegs()
    {
        var graph = new EvidenceGraph();
        // Cast seeding traits at strength, but no discriminating body and
        // no margin leg: decline with both legs named.
        graph.AddHelper(Helper(0, 100) with
        {
            Arg1TypeInfoSites = 90, ResultUsedSites = 95,
        });
        // Exact chain proof whose role the fact does not state.
        graph.AddHelper(Helper(1, 100) with { ChainProven = true, ResultUsedSites = 95 });
        // Body-shape proof only.
        graph.AddHelper(Helper(2, 100) with
        {
            IsInstBody = true, Arg1TypeInfoSites = 30, ResultUsedSites = 95,
        });
        // Too few sites to state any trait.
        graph.AddHelper(Helper(3, 1));
        var decisions = EvidenceResolver.Predict(graph)
            .Where(d => d.Kind == EvidenceDecisionKind.HelperRole).ToList();
        Assert.Equal("declined:insufficient-evidence:trait", decisions[0].Outcome);
        Assert.Equal("declined:insufficient-evidence:chain-proof", decisions[1].Outcome);
        Assert.Equal("declined:insufficient-evidence:body-shape", decisions[2].Outcome);
        Assert.Equal("declined:insufficient-evidence:insufficient", decisions[3].Outcome);
        var castSeeding = Assert.Single(graph.Obligations,
            o => o.Decision == "HelperRole:Cast"
                && o.Provenance.InstructionIndex == 0);
        Assert.Contains("typeinfo-arg1", castSeeding.LegsPresent);
        Assert.Contains("discriminating-body", castSeeding.LegsMissing);
        Assert.Contains("cast-margin", castSeeding.LegsMissing);
        Assert.Contains("chain-proof-role",
            graph.Obligations.Single(o => o.Decision == "HelperRole"
                && o.Provenance.InstructionIndex == 1).LegsMissing);
    }

    [Fact]
    public void DifferCountsHelperAgreementsByRoleAndShape()
    {
        var shadow = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 0,
                "identified:ObjectNew:use-pattern"),
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 1,
                "declined:insufficient-evidence:trait"),
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 2,
                "declined:insufficient-evidence:chain-proof"),
        };
        var current = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 0,
                "identified:ObjectNew:use-pattern"),
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 1,
                "identified:Cast:trait"),
            new EvidenceDecision(EvidenceDecisionKind.HelperRole, 2,
                "declined:insufficient-evidence:chain-proof"),
        };
        var helpers = EvidenceDiffer.Compare(shadow, current)
            .Single(c => c.Kind == EvidenceDecisionKind.HelperRole);
        Assert.Equal(2, helpers.Agreed);
        Assert.Equal(1, helpers.Agreements!["identified:ObjectNew:use-pattern"]);
        Assert.Equal(1, helpers.Disagreements[
            "declined:insufficient-evidence:trait vs identified:Cast:trait"]);
    }

    [Fact]
    public void HelperShadowObservationAggregatesWithoutThrowing()
    {
        var before = EvidenceShadow.Snapshot();
        var prevEnable = EnvSwitches.GetValue(EnvSwitches.EvidenceShadow);
        var prevNo = EnvSwitches.GetValue(EnvSwitches.NoEvidenceShadow);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, "1");
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, null);
            EvidenceShadow.ObserveHelpers(
                () =>
                {
                    var graph = new EvidenceGraph();
                    graph.AddHelper(Helper(0, 40) with { AnchorRole = "ObjectNew" });
                    return graph;
                },
                [new EvidenceDecision(EvidenceDecisionKind.HelperRole, 0,
                    "identified:ObjectNew:anchor")]);
            var after = EvidenceShadow.Snapshot();
            Assert.True(after.Helpers >= before.Helpers + 1);
            Assert.True(after.HelperElapsedMilliseconds >= before.HelperElapsedMilliseconds);
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.EvidenceShadow, prevEnable);
            Environment.SetEnvironmentVariable(EnvSwitches.NoEvidenceShadow, prevNo);
        }
    }
}
