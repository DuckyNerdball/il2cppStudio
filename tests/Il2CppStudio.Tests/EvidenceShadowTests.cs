using Iced.Intel;
using Il2CppStudio.Core.Evidence;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Shared-evidence batch 0: fact schema, facts-alone shadow predictions with
/// proof obligations, the decision differ, and x64 fact production over
/// synthetic instruction bytes. Shadow mode must never change behaviour, so
/// these tests pin the vocabulary and the decline discipline, not emission.
/// </summary>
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
        Assert.Equal(EvidenceOutcomes.Declined, decision.Outcome);
        var obligation = Assert.Single(graph.Obligations);
        Assert.False(obligation.IsSatisfied);
        Assert.Contains("width-exact", obligation.LegsMissing);
        Assert.Contains("base-proven", obligation.LegsMissing);
    }

    [Fact]
    public void ResolverPredictsDirectCallResolvedAndIndirectUnresolved()
    {
        var graph = new EvidenceGraph();
        graph.AddCall(new FactProvenance(0, 0x1000), CallTargetEvidenceKind.DirectAddress, 0x2000);
        graph.AddCall(new FactProvenance(1, 0x1005), CallTargetEvidenceKind.VTableSlot);
        var decisions = EvidenceResolver.Predict(graph);
        Assert.Equal(EvidenceOutcomes.Resolved, decisions[0].Outcome);
        Assert.Equal(EvidenceOutcomes.Unresolved, decisions[1].Outcome);
        // Slot dispatch declines without receiver and slot identity legs.
        Assert.Contains("receiver-type", graph.Obligations[1].LegsMissing);
        Assert.Contains("slot-identity", graph.Obligations[1].LegsMissing);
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
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, EvidenceOutcomes.Resolved),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, EvidenceOutcomes.Resolved),
            new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 2, EvidenceOutcomes.Bound),
        };
        var current = new[]
        {
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 0, EvidenceOutcomes.Resolved),
            new EvidenceDecision(EvidenceDecisionKind.CallResolution, 1, EvidenceOutcomes.Unresolved),
            new EvidenceDecision(EvidenceDecisionKind.GuardDisposition, 3, EvidenceOutcomes.Elided),
        };
        var counts = EvidenceDiffer.Compare(shadow, current);
        var calls = counts.Single(c => c.Kind == EvidenceDecisionKind.CallResolution);
        Assert.Equal(1, calls.Agreed);
        Assert.Equal(1, calls.Disagreements["resolved vs unresolved"]);
        var places = counts.Single(c => c.Kind == EvidenceDecisionKind.PlaceBinding);
        Assert.Equal(1, places.Disagreements["bound vs no-current-decision"]);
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
        EvidenceShadow.Observe(instructions.Count,
            () => X64ShadowEvidence.Build(instructions),
            [new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, 0, EvidenceOutcomes.Bound)],
            ledgerAccountedInstructions: instructions.Count);
        var after = EvidenceShadow.Snapshot();
        if (EvidenceShadow.Enabled)
        {
            Assert.Equal(before.Methods + 1, after.Methods);
            Assert.True(after.Facts > before.Facts);
            Assert.Equal(before.ShadowFailures, after.ShadowFailures);
        }
        else
        {
            Assert.Equal(before.Methods, after.Methods);
        }
    }
}
