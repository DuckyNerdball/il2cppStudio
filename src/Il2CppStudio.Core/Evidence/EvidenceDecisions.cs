namespace Il2CppStudio.Core.Evidence;

/// <summary>The decision families later batches move behind facts, in migration order.</summary>
public enum EvidenceDecisionKind
{
    /// <summary>Batch 1: bind a place to a field, element, slot or decline (shadow differ first).</summary>
    PlaceBinding,
    /// <summary>Batch 2: resolve a call target to an identity or decline (shadow differ first).</summary>
    CallResolution,
    /// <summary>Batch 3: name a runtime helper's role by kind-first cascade or decline (shadow differ first).</summary>
    HelperRole,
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

    // Call shapes (batch 2): the differ ranks the dispatch gap by shape, so
    // both the shadow prediction and the current decision carry the shape.
    public const string CallDirect = "direct";
    public const string CallVTableSlot = "vtable-slot";
    public const string CallInterfaceSlot = "interface-slot";
    public const string CallGlobalSlot = "global-slot";
    public const string CallFrameSlot = "frame-slot";
    public const string CallIndexedSlot = "indexed-slot";
    public const string CallRegister = "register";
    public const string CallUnknown = "unknown";

    /// <summary>Call outcome in differ vocabulary, e.g. <c>resolved:direct</c>.</summary>
    public static string Call(string shape, bool resolved) =>
        $"{(resolved ? Resolved : Unresolved)}:{shape}";

    /// <summary>Current-path elision outcome in differ vocabulary, e.g. <c>elided:direct</c>.</summary>
    public static string CallElided(string shape) => $"{Elided}:{shape}";

    // Helper evidence shapes (batch 3): the strongest evidence family a
    // helper fact states. The differ ranks the helper gap by shape, so both
    // the shadow prediction and the current decision carry it; the role (or
    // decline status) is the middle component, e.g.
    // <c>identified:ObjectNew:use-pattern</c> or
    // <c>declined:insufficient-evidence:trait</c>. Role names are the generic
    // runtime-helper vocabulary, never a site name or address.
    public const string Identified = "identified";
    public const string Ambiguous = "ambiguous";
    public const string InsufficientEvidence = "insufficient-evidence";
    public const string HelperAnchor = "anchor";
    public const string HelperSignature = "signature";
    public const string HelperUsePattern = "use-pattern";
    public const string HelperChainProof = "chain-proof";
    public const string HelperBodyShape = "body-shape";
    public const string HelperTrait = "trait";
    public const string HelperInsufficient = "insufficient";

    /// <summary>Helper identification in differ vocabulary, e.g. <c>identified:Cast:trait</c>.</summary>
    public static string HelperIdentified(string role, string shape) =>
        $"{Identified}:{role}:{shape}";

    /// <summary>Helper decline in differ vocabulary, e.g. <c>declined:ambiguous:signature</c>.</summary>
    public static string HelperDeclined(string status, string shape) =>
        $"{Declined}:{status}:{shape}";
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
            graph.Places.Count + graph.Calls.Count + graph.Helpers.Count + graph.Guards.Count);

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
            // Batch 2 (calls + dispatch, shadow only): shape-aware
            // prediction. No call identity is provable from facts alone —
            // a direct address still needs the metadata map, a slot still
            // needs receiver type and slot identity, a spilled or register
            // target still needs its producer identity — so every shape
            // declines with its missing legs named. The differ therefore
            // counts, per shape, exactly the identity work a real batch-2
            // dispatcher must reproduce (resolved and elided alike) before
            // it may decide; agreements are the sites the current path
            // also leaves unresolved. Argument values are stated as facts
            // but are not an identity leg yet.
            var shape = CallShape(call);
            string[] present;
            string[] missing;
            switch (shape)
            {
                case EvidenceOutcomes.CallDirect:
                    present = call.TargetAddress is not null ? DirectTargetLeg : NoLegs;
                    missing = call.TargetAddress is not null
                        ? TargetIdentityLeg : DirectTargetAndIdentityLegs;
                    break;
                case EvidenceOutcomes.CallVTableSlot:
                case EvidenceOutcomes.CallInterfaceSlot:
                    present = (call.SlotOffset is not null, call.BaseValueId is not null) switch
                    {
                        (true, true) => SlotLegs,
                        (true, false) => SlotLegsNoBase,
                        (false, true) => SlotLegsNoOffset,
                        _ => SlotShapeLeg,
                    };
                    missing = (call.SlotOffset is not null, call.BaseValueId is not null) switch
                    {
                        (true, true) => ReceiverSlotLegs,
                        (true, false) => BaseReceiverSlotLegs,
                        (false, true) => OffsetReceiverSlotLegs,
                        _ => OffsetBaseReceiverSlotLegs,
                    };
                    break;
                case EvidenceOutcomes.CallGlobalSlot:
                    present = call.TargetAddress is not null ? GlobalSlotLegs : GlobalSlotShapeLeg;
                    missing = call.TargetAddress is not null
                        ? TargetIdentityLeg : GlobalAddressAndIdentityLegs;
                    break;
                case EvidenceOutcomes.CallFrameSlot:
                    present = call.SlotOffset is not null ? FrameSlotLegs : FrameSlotShapeLeg;
                    missing = call.SlotOffset is not null
                        ? SpilledTargetLeg : OffsetAndSpilledTargetLegs;
                    break;
                case EvidenceOutcomes.CallIndexedSlot:
                    present = (call.BaseValueId is not null, call.IndexValueId is not null,
                        call.SlotOffset is not null) switch
                    {
                        (true, true, true) => IndexedSlotLegs,
                        (true, false, true) => IndexedSlotLegsNoIndex,
                        _ => CallLegs(call.BaseValueId is not null,
                            call.IndexValueId is not null, call.SlotOffset is not null),
                    };
                    missing = (call.BaseValueId is not null, call.IndexValueId is not null,
                        call.SlotOffset is not null) switch
                    {
                        (true, true, true) => TargetIdentityLeg,
                        (true, false, true) => IndexAndIdentityLegs,
                        _ => MissingCallLegs(call.BaseValueId is not null,
                            call.IndexValueId is not null, call.SlotOffset is not null),
                    };
                    break;
                case EvidenceOutcomes.CallRegister:
                    present = call.TargetValueId is not null ? TargetValueLeg : NoLegs;
                    missing = call.TargetValueId is not null
                        ? TargetIdentityLeg : TargetValueAndIdentityLegs;
                    break;
                default:
                    present = NoLegs;
                    missing = TargetShapeAndIdentityLegs;
                    break;
            }
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.CallResolution), call.Provenance, present, missing));
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.CallResolution,
                call.Provenance.InstructionIndex,
                EvidenceOutcomes.Call(shape, missing.Length == 0)));
        }

        PredictHelpers(graph, decisions);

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

    // Batch 3 (helpers, shadow only): one shared kind-first cascade over
    // helper facts. Anchor and exact-signature evidence name a role
    // outright; the seeding kinds (allocation, guard throw, metadata
    // initialisation, internal-call resolution) are then asked one kind at
    // a time, each accepted only as a veto-clean singleton with a
    // multiplicative margin over the runner-up (metadata initialisation
    // multi-accepts by purity, as variants coexist). Everything else
    // declines with its missing legs named — trait scores without a
    // discriminating margin, body proofs whose role the fact does not
    // state, and chain proofs likewise — so the differ counts, per role
    // and evidence shape, exactly the identity work a real batch-3 cascade
    // must reproduce before it may decide. Seeding candidates also record
    // their own proof obligations (allocation / cast / throw), so the legs
    // each seeding rule used or lacked are data, not control flow.
    private static void PredictHelpers(EvidenceGraph graph, List<EvidenceDecision> decisions)
    {
        if (graph.Helpers.Count == 0) return;
        var winners = HelperCascadeWinners(graph.Helpers);
        foreach (var helper in graph.Helpers)
        {
            var shape = HelperShape(helper);
            var present = HelperLegsPresent(helper);
            string outcome;
            List<string> missing;
            if (helper.AnchorRole is { } anchorRole)
            {
                outcome = EvidenceOutcomes.HelperIdentified(anchorRole, shape);
                missing = [];
            }
            else if (helper.SignatureRole is { } signatureRole)
            {
                outcome = EvidenceOutcomes.HelperIdentified(signatureRole, shape);
                missing = [];
            }
            else if (winners.TryGetValue(helper.Id, out var winnerRole))
            {
                present.Add(winnerRole == MetadataInitRole
                    ? "slot-address-purity" : "singleton-margin");
                present.Add("veto-clear");
                outcome = EvidenceOutcomes.HelperIdentified(winnerRole, shape);
                missing = [];
            }
            else
            {
                var ambiguous = helper.SignatureAmbiguous
                    || HelperPatternFamilies(helper) >= 2
                    || Agrees(helper.Arg0TypeInfoSites, helper)
                        && Agrees(helper.Arg1TypeInfoSites, helper);
                missing = shape switch
                {
                    EvidenceOutcomes.HelperSignature => ["signature-role"],
                    EvidenceOutcomes.HelperUsePattern => ["singleton-margin", "veto-clear"],
                    EvidenceOutcomes.HelperChainProof => ["chain-proof-role"],
                    EvidenceOutcomes.HelperBodyShape => ["body-shape-role", "trait-margin"],
                    EvidenceOutcomes.HelperTrait => ["discriminating-trait", "trait-margin"],
                    _ => ["call-sites", "discriminating-trait"],
                };
                outcome = EvidenceOutcomes.HelperDeclined(
                    ambiguous ? EvidenceOutcomes.Ambiguous
                        : EvidenceOutcomes.InsufficientEvidence, shape);
            }
            graph.AddObligation(new ProofObligation(
                nameof(EvidenceDecisionKind.HelperRole), helper.Provenance, present, missing));
            AddHelperSeedingObligations(graph, helper, winners);
            decisions.Add(new EvidenceDecision(EvidenceDecisionKind.HelperRole,
                helper.Provenance.InstructionIndex, outcome));
        }
    }

    // Seeding role names in the generic runtime-helper vocabulary; the
    // producer states current decisions in the same names.
    private const string ObjectNewRole = "ObjectNew";
    private const string CastRole = "Cast";
    private const string ThrowHelperRole = "ThrowHelper";
    private const string MetadataInitRole = "MetadataInit";
    private const string ResolveInternalCallRole = "ResolveInternalCall";

    /// <summary>
    /// Kind-first singleton acceptance over all helper facts, mirroring the
    /// current use-pattern rules: a seeding kind names a target only when
    /// exactly one veto-clean candidate carries the pattern evidence at
    /// scale and several times the runner-up. Metadata initialisation is
    /// the one multi-accept family, gated by purity instead of margin.
    /// </summary>
    private static Dictionary<int, string> HelperCascadeWinners(
        IReadOnlyList<HelperFact> helpers)
    {
        var winners = new Dictionary<int, string>();
        void Singleton(string role, Func<HelperFact, int> evidenceOf,
            Func<HelperFact, bool> vetoed, int minEvidence, double margin)
        {
            var ordered = helpers
                .Where(h => !vetoed(h) && evidenceOf(h) > 0)
                .OrderByDescending(evidenceOf).ThenBy(h => h.Id).ToList();
            if (ordered.Count == 0 || evidenceOf(ordered[0]) < minEvidence) return;
            if (ordered.Count > 1 && evidenceOf(ordered[0]) < margin * evidenceOf(ordered[1]))
                return;
            winners.TryAdd(ordered[0].Id, role);
        }

        Singleton(ObjectNewRole, h => h.AllocatorPatternSites,
            h => h.Int3FollowedSites > 0 || Ratio(h.ResultUsedSites, h) < 0.8
                || Ratio(h.Arg1TypeInfoSites, h) >= 0.1
                || h.GuardNullPatternSites + h.GuardBoundsPatternSites > 0,
            minEvidence: 10, margin: 3);
        Singleton(ResolveInternalCallRole, h => h.ResolverPatternSites,
            h => h.Int3FollowedSites > 0 || Ratio(h.ResultUsedSites, h) < 0.8
                || h.ResolverPatternSites < 0.5 * h.Sites
                || h.GuardNullPatternSites + h.GuardBoundsPatternSites > 0,
            minEvidence: 10, margin: 3);
        foreach (var guardEvidence in new Func<HelperFact, int>[]
                 { h => h.GuardNullPatternSites, h => h.GuardBoundsPatternSites })
            Singleton(ThrowHelperRole, guardEvidence,
                h => guardEvidence(h) < 0.75 * h.Sites
                    || Ratio(h.ResultUsedSites, h) >= 0.1
                    || Ratio(h.Arg0SetSites, h) >= 0.5
                    || h.AllocatorPatternSites > 0 || h.ResolverPatternSites > 0,
                minEvidence: 50, margin: 4);
        foreach (var helper in helpers)
        {
            if (helper.SlotAddressPatternSites < 10 || helper.Sites <= 0
                || helper.SlotAddressPatternSites < 0.9 * helper.Sites
                || helper.Int3FollowedSites > 0 || helper.AllocatorPatternSites > 0
                || helper.ResolverPatternSites > 0
                || helper.GuardNullPatternSites + helper.GuardBoundsPatternSites > 0)
                continue;
            winners.TryAdd(helper.Id, MetadataInitRole);
        }
        return winners;
    }

    /// <summary>
    /// Allocation / cast / throw seeding obligations for one helper fact,
    /// recorded only when the seeding trait legs are present at strength:
    /// the legs the seeding rule used, and the legs still missing before
    /// the cascade may name that role from facts alone.
    /// </summary>
    private static void AddHelperSeedingObligations(
        EvidenceGraph graph, HelperFact helper, IReadOnlyDictionary<int, string> winners)
    {
        var identifiedAs = helper.AnchorRole ?? helper.SignatureRole
            ?? winners.GetValueOrDefault(helper.Id);
        if (Agrees(helper.Arg0TypeInfoSites, helper) && Ratio(helper.ResultUsedSites, helper) >= 0.8)
        {
            var present = new List<string> { "typeinfo-arg0", "result-used" };
            var missing = new List<string>();
            if (helper.AllocatorPatternSites > 0) present.Add("allocator-pattern");
            else missing.Add("allocator-pattern");
            if (identifiedAs == ObjectNewRole) missing.Clear();
            else missing.Add("singleton-margin");
            graph.AddObligation(new ProofObligation(
                $"{nameof(EvidenceDecisionKind.HelperRole)}:{ObjectNewRole}",
                helper.Provenance, present, missing));
        }
        if (Agrees(helper.Arg1TypeInfoSites, helper) && Ratio(helper.ResultUsedSites, helper) >= 0.8)
        {
            var present = new List<string> { "typeinfo-arg1", "result-used" };
            var missing = new List<string>();
            if (helper.IsInstBody) present.Add("isinst-body");
            else missing.Add("discriminating-body");
            if (identifiedAs == CastRole) missing.Clear();
            else missing.Add("cast-margin");
            graph.AddObligation(new ProofObligation(
                $"{nameof(EvidenceDecisionKind.HelperRole)}:{CastRole}",
                helper.Provenance, present, missing));
        }
        if (helper.GuardNullPatternSites + helper.GuardBoundsPatternSites > 0
            || Ratio(helper.TrapFollowedSites, helper) >= 0.8 && helper.Sites >= 2
            || helper.NeverReturnsBody)
        {
            var present = new List<string>();
            var missing = new List<string>();
            if (helper.GuardNullPatternSites + helper.GuardBoundsPatternSites > 0)
                present.Add("guard-pattern");
            else missing.Add("guard-pattern");
            if (Ratio(helper.TrapFollowedSites, helper) >= 0.8 && helper.Sites >= 2)
                present.Add("trap-followed");
            if (helper.NeverReturnsBody) present.Add("never-returns-body");
            if (identifiedAs == ThrowHelperRole) missing.Clear();
            else missing.Add("singleton-margin");
            graph.AddObligation(new ProofObligation(
                $"{nameof(EvidenceDecisionKind.HelperRole)}:{ThrowHelperRole}",
                helper.Provenance, present, missing));
        }
    }

    private static List<string> HelperLegsPresent(HelperFact helper)
    {
        var present = new List<string>();
        if (helper.Sites >= 2) present.Add("call-sites");
        if (helper.AnchorRole is not null) present.Add("anchor-role");
        if (helper.SignatureRole is not null) present.Add("signature-role");
        if (helper.SignatureAmbiguous) present.Add("signature-candidates");
        if (helper.AllocatorPatternSites > 0) present.Add("allocator-pattern");
        if (helper.GuardNullPatternSites + helper.GuardBoundsPatternSites > 0)
            present.Add("guard-pattern");
        if (helper.ResolverPatternSites > 0) present.Add("resolver-pattern");
        if (helper.SlotAddressPatternSites > 0) present.Add("slot-address-pattern");
        if (helper.ChainProven) present.Add("chain-proof");
        if (helper.IsInstBody) present.Add("isinst-body");
        if (helper.ClassInitGateBody) present.Add("class-init-gate-body");
        if (helper.NeverReturnsBody) present.Add("never-returns-body");
        if (Agrees(helper.Arg0TypeInfoSites, helper)) present.Add("typeinfo-arg0");
        if (Agrees(helper.Arg1TypeInfoSites, helper)) present.Add("typeinfo-arg1");
        if (helper.Sites >= 2 && Ratio(helper.ResultUsedSites, helper) >= 0.8)
            present.Add("result-used");
        if (helper.Sites >= 2 && Ratio(helper.ResultUsedSites, helper) < 0.1)
            present.Add("result-ignored");
        if (helper.Sites >= 2 && Ratio(helper.TrapFollowedSites, helper) >= 0.8)
            present.Add("trap-followed");
        if (helper.NextCallRaiseRatio >= 0.8) present.Add("next-call-raise");
        return present;
    }

    private static int HelperPatternFamilies(HelperFact helper) =>
        (helper.AllocatorPatternSites > 0 ? 1 : 0)
        + (helper.GuardNullPatternSites + helper.GuardBoundsPatternSites > 0 ? 1 : 0)
        + (helper.ResolverPatternSites > 0 ? 1 : 0)
        + (helper.SlotAddressPatternSites > 0 ? 1 : 0);

    private static double Ratio(int sites, HelperFact helper) =>
        helper.Sites == 0 ? 0 : (double)sites / helper.Sites;

    // Statistical agreement at majority strength, mirroring the current
    // trait thresholds: a minority trait never seeds a role.
    private static bool Agrees(int sites, HelperFact helper) =>
        helper.Sites >= 2 && Ratio(sites, helper) >= (helper.Sites >= 10 ? 0.5 : 0.8);

    /// <summary>
    /// The differ shape of a helper fact: the strongest evidence family it
    /// states, anchor and signature first, then use-pattern, chain proof,
    /// body shape, trait statistics, and finally insufficient sites.
    /// </summary>
    public static string HelperShape(HelperFact helper)
    {
        if (helper.AnchorRole is not null) return EvidenceOutcomes.HelperAnchor;
        if (helper.SignatureRole is not null || helper.SignatureAmbiguous)
            return EvidenceOutcomes.HelperSignature;
        if (HelperPatternFamilies(helper) > 0) return EvidenceOutcomes.HelperUsePattern;
        if (helper.ChainProven) return EvidenceOutcomes.HelperChainProof;
        if (helper.IsInstBody || helper.ClassInitGateBody || helper.NeverReturnsBody)
            return EvidenceOutcomes.HelperBodyShape;
        return helper.Sites >= 2
            ? EvidenceOutcomes.HelperTrait : EvidenceOutcomes.HelperInsufficient;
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
    private static readonly string[] DirectTargetLeg = ["direct-target"];
    private static readonly string[] TargetIdentityLeg = ["target-identity"];
    private static readonly string[] DirectTargetAndIdentityLegs =
        ["direct-target", "target-identity"];
    private static readonly string[] SlotShapeLeg = ["slot-shape"];
    private static readonly string[] SlotLegs = ["slot-shape", "slot-offset", "base-value"];
    private static readonly string[] SlotLegsNoBase = ["slot-shape", "slot-offset"];
    private static readonly string[] SlotLegsNoOffset = ["slot-shape", "base-value"];
    private static readonly string[] ReceiverSlotLegs = ["receiver-type", "slot-identity"];
    private static readonly string[] BaseReceiverSlotLegs =
        ["base-value", "receiver-type", "slot-identity"];
    private static readonly string[] OffsetReceiverSlotLegs =
        ["slot-offset", "receiver-type", "slot-identity"];
    private static readonly string[] OffsetBaseReceiverSlotLegs =
        ["slot-offset", "base-value", "receiver-type", "slot-identity"];
    private static readonly string[] GlobalSlotShapeLeg = ["global-slot-shape"];
    private static readonly string[] GlobalSlotLegs = ["global-slot-shape", "global-address"];
    private static readonly string[] GlobalAddressAndIdentityLegs =
        ["global-address", "target-identity"];
    private static readonly string[] FrameSlotShapeLeg = ["frame-slot-shape"];
    private static readonly string[] FrameSlotLegs = ["frame-slot-shape", "slot-offset"];
    private static readonly string[] SpilledTargetLeg = ["spilled-target-identity"];
    private static readonly string[] OffsetAndSpilledTargetLegs =
        ["slot-offset", "spilled-target-identity"];
    private static readonly string[] IndexedSlotLegs =
        ["indexed-slot-shape", "base-value", "index-value", "slot-offset"];
    private static readonly string[] IndexedSlotLegsNoIndex =
        ["indexed-slot-shape", "base-value", "slot-offset"];
    private static readonly string[] IndexAndIdentityLegs = ["index-value", "target-identity"];
    private static readonly string[] TargetValueLeg = ["target-value"];
    private static readonly string[] TargetValueAndIdentityLegs =
        ["target-value", "target-identity"];
    private static readonly string[] TargetShapeAndIdentityLegs =
        ["target-shape", "target-identity"];

    private static string[] CallLegs(bool baseValue, bool index, bool offset)
    {
        var legs = new List<string>(4) { "indexed-slot-shape" };
        if (baseValue) legs.Add("base-value");
        if (index) legs.Add("index-value");
        if (offset) legs.Add("slot-offset");
        return [.. legs];
    }

    private static string[] MissingCallLegs(bool baseValue, bool index, bool offset)
    {
        var legs = new List<string>(4);
        if (!baseValue) legs.Add("base-value");
        if (!index) legs.Add("index-value");
        if (!offset) legs.Add("slot-offset");
        legs.Add("target-identity");
        return [.. legs];
    }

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
    /// <summary>The differ shape of a call fact, from its target evidence kind.</summary>
    public static string CallShape(CallFact call) => call.TargetKind switch
    {
        CallTargetEvidenceKind.DirectAddress => EvidenceOutcomes.CallDirect,
        CallTargetEvidenceKind.VTableSlot => EvidenceOutcomes.CallVTableSlot,
        CallTargetEvidenceKind.InterfaceSlot => EvidenceOutcomes.CallInterfaceSlot,
        CallTargetEvidenceKind.GlobalSlot => EvidenceOutcomes.CallGlobalSlot,
        CallTargetEvidenceKind.FrameSlot => EvidenceOutcomes.CallFrameSlot,
        CallTargetEvidenceKind.IndexedSlot => EvidenceOutcomes.CallIndexedSlot,
        CallTargetEvidenceKind.Indirect => EvidenceOutcomes.CallRegister,
        _ => EvidenceOutcomes.CallUnknown,
    };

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
