namespace Il2CppStudio.Core.Evidence;

/// <summary>The decision families later batches move behind facts, in migration order.</summary>
public enum EvidenceDecisionKind
{
    /// <summary>Batch 1: bind a place to a field, element, slot or decline (shadow differ first).</summary>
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

    // Place shapes (batch 1): the differ ranks the place gap by shape, so both
    // the shadow prediction and the current decision carry the shape.
    public const string PlaceFrame = "frame";
    public const string PlaceValue = "value";
    public const string PlaceIndexed = "indexed";
    public const string PlaceInstructionPointer = "instruction-pointer";
    public const string PlaceAbsolute = "absolute";
    public const string PlaceUnknown = "unknown";

    /// <summary>Place outcome in differ vocabulary, e.g. <c>bound:frame</c>.</summary>
    public static string Place(string shape, bool bound) =>
        $"{(bound ? Bound : Declined)}:{shape}";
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
            // Batch 1 (places, shadow only): shape-aware prediction. A frame
            // place is bound from facts alone — base plus offset plus width
            // is the whole slot identity. Every other shape declines with
            // the missing leg named, because facts alone do not carry the
            // member, element or global identity the current path proves
            // from metadata and register provenance. The differ therefore
            // counts, per shape, exactly the identity work a real batch-1
            // binder must reproduce before it may decide.
            var shape = PlaceShape(place);
            var widthExact = place.WidthBytes > 0;
            var baseProven = shape switch
            {
                EvidenceOutcomes.PlaceFrame => true,
                EvidenceOutcomes.PlaceInstructionPointer or EvidenceOutcomes.PlaceAbsolute =>
                    place.AbsoluteAddress is not null,
                _ => place.BaseValueId is not null,
            };
            // Leg lists are shared immutable arrays per shape/leg combination:
            // the shadow runs per method and must not spend the census speed
            // it is only observing.
            string[] present;
            string[] missing;
            switch (shape)
            {
                case EvidenceOutcomes.PlaceFrame:
                    present = widthExact ? FrameLegs : FrameLegsNoWidth;
                    missing = widthExact ? NoLegs : WidthLeg;
                    break;
                case EvidenceOutcomes.PlaceIndexed:
                    present = (widthExact, baseProven, place.IndexValueId is not null, place.IndexScale > 0) switch
                    {
                        (true, true, true, true) => IndexedLegs,
                        (true, true, false, true) => IndexedLegsNoIndex,
                        _ => Legs(widthExact, baseProven,
                            place.IndexValueId is not null, place.IndexScale > 0),
                    };
                    missing = (widthExact, baseProven, place.IndexValueId is not null, place.IndexScale > 0) switch
                    {
                        (true, true, true, true) => ElementBindingLeg,
                        (true, true, false, true) => IndexAndElementLegs,
                        _ => MissingLegs(widthExact, baseProven,
                            place.IndexValueId is not null, place.IndexScale > 0),
                    };
                    break;
                case EvidenceOutcomes.PlaceInstructionPointer:
                case EvidenceOutcomes.PlaceAbsolute:
                    present = (widthExact, baseProven) switch
                    {
                        (true, true) => WidthBaseLegs,
                        (true, false) => WidthLeg,
                        (false, true) => BaseLeg,
                        _ => NoLegs,
                    };
                    missing = (widthExact, baseProven) switch
                    {
                        (true, true) => GlobalBindingLeg,
                        (true, false) => BaseAndGlobalLegs,
                        (false, true) => WidthAndGlobalLegs,
                        _ => WidthBaseGlobalLegs,
                    };
                    break;
                default:
                    present = (widthExact, baseProven) switch
                    {
                        (true, true) => WidthBaseLegs,
                        (true, false) => WidthLeg,
                        (false, true) => BaseLeg,
                        _ => NoLegs,
                    };
                    missing = (widthExact, baseProven) switch
                    {
                        (true, true) => MemberBindingLeg,
                        (true, false) => BaseAndMemberLegs,
                        (false, true) => WidthAndMemberLegs,
                        _ => WidthBaseMemberLegs,
                    };
                    break;
            }
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.PlaceBinding), place.Provenance, present, missing));
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.PlaceBinding,
                place.Provenance.InstructionIndex,
                EvidenceOutcomes.Place(shape, missing.Length == 0)));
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

    private static readonly string[] NoLegs = [];
    private static readonly string[] WidthLeg = ["width-exact"];
    private static readonly string[] BaseLeg = ["base-proven"];
    private static readonly string[] WidthBaseLegs = ["width-exact", "base-proven"];
    private static readonly string[] FrameLegs = ["width-exact", "base-proven", "slot-identity"];
    private static readonly string[] FrameLegsNoWidth = ["base-proven", "slot-identity"];
    private static readonly string[] IndexedLegs =
        ["width-exact", "base-proven", "index-proven", "index-scale"];
    private static readonly string[] IndexedLegsNoIndex =
        ["width-exact", "base-proven", "index-scale"];
    private static readonly string[] MemberBindingLeg = ["member-binding"];
    private static readonly string[] BaseAndMemberLegs = ["base-proven", "member-binding"];
    private static readonly string[] WidthAndMemberLegs = ["width-exact", "member-binding"];
    private static readonly string[] WidthBaseMemberLegs =
        ["width-exact", "base-proven", "member-binding"];
    private static readonly string[] GlobalBindingLeg = ["global-binding"];
    private static readonly string[] BaseAndGlobalLegs = ["base-proven", "global-binding"];
    private static readonly string[] WidthAndGlobalLegs = ["width-exact", "global-binding"];
    private static readonly string[] WidthBaseGlobalLegs =
        ["width-exact", "base-proven", "global-binding"];
    private static readonly string[] ElementBindingLeg = ["element-binding"];
    private static readonly string[] IndexAndElementLegs = ["index-proven", "element-binding"];

    private static string[] Legs(bool width, bool baseProven, bool index, bool scale)
    {
        var legs = new List<string>(4);
        if (width) legs.Add("width-exact");
        if (baseProven) legs.Add("base-proven");
        if (index) legs.Add("index-proven");
        if (scale) legs.Add("index-scale");
        return [.. legs];
    }

    private static string[] MissingLegs(bool width, bool baseProven, bool index, bool scale)
    {
        var legs = new List<string>(5);
        if (!width) legs.Add("width-exact");
        if (!baseProven) legs.Add("base-proven");
        if (!index) legs.Add("index-proven");
        if (!scale) legs.Add("index-scale");
        legs.Add("element-binding");
        return [.. legs];
    }

    /// <summary>
    /// The differ shape of a place fact. An indexed place is its own shape
    /// whatever its base, because element binding is the missing leg; a
    /// producer that stated no base kind falls back to what the ids prove.
    /// </summary>
    public static string PlaceShape(PlaceFact place)
    {
        if (place.HasIndex || place.IndexValueId is not null)
            return EvidenceOutcomes.PlaceIndexed;
        return place.BaseKind switch
        {
            PlaceBaseKind.Frame => EvidenceOutcomes.PlaceFrame,
            PlaceBaseKind.Value => EvidenceOutcomes.PlaceValue,
            PlaceBaseKind.InstructionPointer => EvidenceOutcomes.PlaceInstructionPointer,
            PlaceBaseKind.Absolute => EvidenceOutcomes.PlaceAbsolute,
            _ => place.AbsoluteAddress is not null ? EvidenceOutcomes.PlaceAbsolute
                : place.BaseValueId is not null ? EvidenceOutcomes.PlaceValue
                : EvidenceOutcomes.PlaceUnknown,
        };
    }
}

/// <summary>Agreement and disagreement counts for one decision family. Counts only.</summary>
public sealed record EvidenceDifferCounts(
    EvidenceDecisionKind Kind,
    long Agreed,
    IReadOnlyDictionary<string, long> Disagreements,
    IReadOnlyDictionary<string, long>? Agreements = null)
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
        var agreements = new Dictionary<(EvidenceDecisionKind, string), long>();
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
            {
                agreed[decision.Kind] = agreed.GetValueOrDefault(decision.Kind) + 1;
                var agreeKey = (decision.Kind, decision.Outcome);
                agreements[agreeKey] = agreements.GetValueOrDefault(agreeKey) + 1;
            }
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
                        StringComparer.Ordinal),
                agreements
                    .Where(kv => kv.Key.Item1 == kind)
                    .ToDictionary(kv => kv.Key.Item2, kv => kv.Value,
                        StringComparer.Ordinal)))
            .ToList();
    }
}
