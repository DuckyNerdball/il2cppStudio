namespace Il2CppStudio.Core.Evidence;

/// <summary>The decision families later batches move behind facts, in migration order.</summary>
public enum EvidenceDecisionKind
{
    /// <summary>Batch 1: bind a place to a field, element, slot or decline.</summary>
    PlaceBinding,
    /// <summary>Batch 2: resolve a call target to an identity or decline.</summary>
    CallResolution,
    /// <summary>Batch 4: elide a guard as runtime plumbing or emit it as a check.</summary>
    GuardDisposition,
}

/// <summary>
/// One decision, keyed by the instruction it belongs to so a shadow prediction
/// and the current path's decision meet on the same key. Outcomes are generic
/// vocabulary only — no names, no addresses — so differ counts can be reported
/// anywhere.
/// </summary>
public sealed record EvidenceDecision(
    EvidenceDecisionKind Kind,
    int InstructionIndex,
    string Outcome);

/// <summary>Generic outcome vocabulary shared by shadow predictions and current decisions.</summary>
public static class EvidenceOutcomes
{
    public const string Bound = "bound";
    public const string Declined = "declined";
    public const string Resolved = "resolved";
    public const string Unresolved = "unresolved";
    public const string Elided = "elided";
    public const string Emitted = "emitted";
    /// <summary>The current path made a decision the shadow layer has no fact for.</summary>
    public const string NoFact = "no-fact";
    /// <summary>The shadow layer predicted where the current path made no decision.</summary>
    public const string NoCurrentDecision = "no-current-decision";
}

/// <summary>
/// Shared identity resolution in shadow form: predictions from facts alone,
/// with no metadata and no architecture knowledge. Each prediction records its
/// proof obligation on the graph; a missing leg declines instead of guessing.
/// These rules are deliberately the floor, not the target — the differ counts
/// exactly how far facts-alone resolution is from the current path, and each
/// later batch closes its family's gap with metadata-backed proof legs before
/// it is allowed to decide for real.
/// </summary>
public static class EvidenceResolver
{
    public static IReadOnlyList<EvidenceDecision> Predict(EvidenceGraph graph)
    {
        var decisions = new List<EvidenceDecision>(
            graph.Places.Count + graph.Calls.Count + graph.Guards.Count);

        foreach (var place in graph.Places)
        {
            var present = new List<string>();
            var missing = new List<string>();
            if (place.WidthBytes > 0) present.Add("width-exact");
            else missing.Add("width-exact");
            if (place.BaseValueId is not null || place.AbsoluteAddress is not null)
                present.Add("base-proven");
            else
                missing.Add("base-proven");
            // Offset-to-member binding needs metadata; that leg arrives with batch 1.
            missing.Add("member-binding");
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.PlaceBinding), place.Provenance, present, missing));
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.PlaceBinding,
                place.Provenance.InstructionIndex,
                missing.Count == 1 ? EvidenceOutcomes.Bound : EvidenceOutcomes.Declined));
        }

        foreach (var call in graph.Calls)
        {
            var present = new List<string>();
            var missing = new List<string>();
            switch (call.TargetKind)
            {
                case CallTargetEvidenceKind.DirectAddress:
                    present.Add("direct-target");
                    break;
                case CallTargetEvidenceKind.VTableSlot:
                    present.Add("vtable-slot-shape");
                    missing.Add("receiver-type");
                    missing.Add("slot-identity");
                    break;
                case CallTargetEvidenceKind.InterfaceSlot:
                    present.Add("interface-slot-shape");
                    missing.Add("receiver-type");
                    missing.Add("slot-identity");
                    break;
                default:
                    missing.Add("target-identity");
                    break;
            }
            // Target-to-identity binding needs metadata; that leg arrives with batch 2.
            if (call.TargetKind == CallTargetEvidenceKind.DirectAddress)
                missing.Add("target-identity");
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.CallResolution), call.Provenance, present, missing));
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.CallResolution,
                call.Provenance.InstructionIndex,
                call.TargetKind == CallTargetEvidenceKind.DirectAddress
                    ? EvidenceOutcomes.Resolved
                    : EvidenceOutcomes.Unresolved));
        }

        foreach (var guard in graph.Guards)
        {
            var present = new List<string>();
            var missing = new List<string>();
            if (guard.Compare != GuardCompareKind.Unknown) present.Add("compare-shape");
            else missing.Add("compare-shape");
            if (guard.ColdTargetAddress is not null) present.Add("cold-target");
            else missing.Add("cold-target");
            // Proving the cold block is runtime plumbing needs the block graph
            // and metadata; that leg arrives with batch 4.
            missing.Add("cold-block-proof");
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.GuardDisposition), guard.Provenance, present, missing));
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.GuardDisposition,
                guard.Provenance.InstructionIndex,
                guard.Compare is GuardCompareKind.NullTest or GuardCompareKind.KlassCompare
                    or GuardCompareKind.BoundsCompare or GuardCompareKind.InitFlagTest
                    ? EvidenceOutcomes.Elided
                    : EvidenceOutcomes.Emitted));
        }

        return decisions;
    }
}

/// <summary>Agreement and disagreement counts for one decision family. Counts only.</summary>
public sealed record EvidenceDifferCounts(
    EvidenceDecisionKind Kind,
    long Agreed,
    IReadOnlyDictionary<string, long> Disagreements)
{
    public long Disagreed => Disagreements.Values.Sum();
    public long Total => Agreed + Disagreed;
}

/// <summary>
/// Compares shadow predictions against the current path's decisions on the
/// same keys. A disagreement is recorded as
/// <c>shadow-outcome vs current-outcome</c> under its family — generic counts
/// that rank the remaining gap per family without naming any site.
/// </summary>
public static class EvidenceDiffer
{
    public static IReadOnlyList<EvidenceDifferCounts> Compare(
        IReadOnlyList<EvidenceDecision> shadow,
        IReadOnlyList<EvidenceDecision> current)
    {
        var currentByKey = new Dictionary<(EvidenceDecisionKind, int), string>(current.Count);
        foreach (var decision in current)
            currentByKey.TryAdd((decision.Kind, decision.InstructionIndex), decision.Outcome);

        var agreed = new Dictionary<EvidenceDecisionKind, long>();
        var disagreements = new Dictionary<(EvidenceDecisionKind, string, string), long>();
        var shadowKeys = new HashSet<(EvidenceDecisionKind, int)>(shadow.Count);

        void Disagree(EvidenceDecisionKind kind, string shadowOutcome, string currentOutcome)
        {
            var key = (kind, shadowOutcome, currentOutcome);
            disagreements[key] = disagreements.GetValueOrDefault(key) + 1;
        }

        foreach (var decision in shadow)
        {
            var key = (decision.Kind, decision.InstructionIndex);
            if (!shadowKeys.Add(key)) continue;
            if (!currentByKey.TryGetValue(key, out var currentOutcome))
                Disagree(decision.Kind, decision.Outcome, EvidenceOutcomes.NoCurrentDecision);
            else if (currentOutcome == decision.Outcome)
                agreed[decision.Kind] = agreed.GetValueOrDefault(decision.Kind) + 1;
            else
                Disagree(decision.Kind, decision.Outcome, currentOutcome);
        }

        foreach (var decision in current)
        {
            if (!shadowKeys.Contains((decision.Kind, decision.InstructionIndex)))
                Disagree(decision.Kind, EvidenceOutcomes.NoFact, decision.Outcome);
        }

        return Enum.GetValues<EvidenceDecisionKind>()
            .Select(kind => new EvidenceDifferCounts(
                kind,
                agreed.GetValueOrDefault(kind),
                disagreements
                    .Where(kv => kv.Key.Item1 == kind)
                    .ToDictionary(kv => $"{kv.Key.Item2} vs {kv.Key.Item3}", kv => kv.Value,
                        StringComparer.Ordinal)))
            .ToList();
    }
}
