namespace Il2CppStudio.Core.Evidence;

/// <summary>
/// Shared evidence layer, batches 0-3 (schema + shadow mode; batch 1 places, batch 2 calls,
/// batch 3 helpers). Architecture decoders
/// state facts; they never decide managed meaning. Managed meaning is decided
/// once, in shared code, from facts plus metadata — so a mechanism proven on
/// one architecture exists on the others for the cost of a decoder and an ABI
/// table, not a second copy of every identity mechanism.
///
/// Batches 0-3 change no behaviour: the x64 lifter and the runtime-helper
/// classification emit facts alongside the current path, shared shadow
/// resolution predicts the decisions later batches will own (places, then
/// calls and dispatch, then helper roles, then guards), and a differ counts
/// where the prediction and the current path disagree, by shape per family.
/// Emission, census and the provenance ledger are untouched. The kill-switch is
/// <see cref="EnvSwitches.NoEvidenceShadow"/>.
///
/// Facts are immutable and append-only, and every fact carries provenance
/// (instruction index and address within its method) so the ledger stays
/// exact when a later batch binds a fact to a ledger entry.
/// </summary>
public readonly record struct FactProvenance(int InstructionIndex, ulong Address);

/// <summary>How a value came to exist, stated by the decoder; no managed type yet.</summary>
public enum ValueDefinitionKind
{
    Constant,
    Load,
    CallResult,
    Phi,
    Arithmetic,
    Parameter,
    /// <summary>No definition is proven; <see cref="ValueFact.UndefinedReason"/> says why.</summary>
    Undefined,
}

/// <summary>
/// One SSA-like value: machine width first, managed meaning later. Width
/// honesty precedes typing — partial writes and junk above the demanded width
/// are represented faithfully and narrowed only with a demanded-bits proof.
/// </summary>
public sealed record ValueFact(
    int Id,
    FactProvenance Provenance,
    int WidthBytes,
    ValueDefinitionKind Definition,
    ulong? Constant = null,
    ulong? DemandedBitsMask = null,
    string? UndefinedReason = null);

/// <summary>What a place access does, before the place is bound to a field or element.</summary>
public enum PlaceAccessKind
{
    Load,
    Store,
    ReadModifyWrite,
    AddressOf,
}

/// <summary>
/// What the decoder can prove about a place's base, before identity binding.
/// This is shape, not meaning: a frame base plus offset is a complete slot
/// identity, a value base plus offset still needs a member binding, and an
/// instruction-pointer or absolute base still needs a global binding.
/// </summary>
public enum PlaceBaseKind
{
    /// <summary>No base shape proven (or not stated by an older producer).</summary>
    Unknown,
    /// <summary>Base is a proven value (object, struct address, descriptor...).</summary>
    Value,
    /// <summary>Base is the frame/stack pointer; offset names the slot.</summary>
    Frame,
    /// <summary>Base is the instruction pointer; the target address is absolute.</summary>
    InstructionPointer,
    /// <summary>No base register; the displacement itself is the address.</summary>
    Absolute,
}

/// <summary>
/// One memory place: base value plus offset and width, unresolved until the
/// identity layer binds it (field, element, class field, generic-context
/// entry, statics, frame slot, or unknown-with-reason). A null
/// <see cref="BaseValueId"/> with <see cref="AbsoluteAddress"/> set is an
/// absolute place; both null is a place whose base is not proven, which the
/// binder must decline rather than guess. An indexed place states its index
/// value and scale; element binding needs both plus the element identity.
/// </summary>
public sealed record PlaceFact(
    int Id,
    FactProvenance Provenance,
    int? BaseValueId,
    long Offset,
    int WidthBytes,
    PlaceAccessKind Access,
    ulong? AbsoluteAddress = null,
    bool SignExtended = false,
    bool ZeroExtended = false,
    PlaceBaseKind BaseKind = PlaceBaseKind.Unknown,
    int? IndexValueId = null,
    int IndexScale = 1,
    bool HasIndex = false);

/// <summary>What the decoder can prove about a call target, before identity resolution.</summary>
public enum CallTargetEvidenceKind
{
    /// <summary>Direct branch to a known address.</summary>
    DirectAddress,
    /// <summary>Target loaded through a vtable-shaped slot.</summary>
    VTableSlot,
    /// <summary>Target loaded through an interface-dispatch-shaped slot.</summary>
    InterfaceSlot,
    /// <summary>Target loaded through a global slot (instruction-pointer-relative or absolute).</summary>
    GlobalSlot,
    /// <summary>Target loaded through a frame slot: a spilled function pointer.</summary>
    FrameSlot,
    /// <summary>Target loaded through an indexed slot (base plus scaled index).</summary>
    IndexedSlot,
    /// <summary>Indirect through a register, or a memory operand with no slot shape proven.</summary>
    Indirect,
    /// <summary>Target shape not classified by the decoder.</summary>
    Unknown,
}

/// <summary>
/// One call site: target evidence, argument values by ABI role (position, in
/// the decoder's ABI order; -1 where that position's value is not proven),
/// the result value when one is produced, and noreturn evidence when proven.
/// A slot-shaped target states its slot offset and the proven base (receiver
/// or table) and index values; a register target states its proven value.
/// Shape only: which managed identity a slot or address names is decided by
/// the shared identity layer from metadata, never by the decoder.
/// </summary>
public sealed record CallFact(
    int Id,
    FactProvenance Provenance,
    CallTargetEvidenceKind TargetKind,
    ulong? TargetAddress = null,
    IReadOnlyList<int>? ArgumentValueIds = null,
    int? ResultValueId = null,
    bool NoreturnProven = false,
    long? SlotOffset = null,
    int? BaseValueId = null,
    int? IndexValueId = null,
    int? TargetValueId = null);

/// <summary>
/// One non-metadata call target's helper evidence (batch 3), stated in
/// architecture-neutral vocabulary: call-site trait counters by argument
/// position and result use, use-pattern counters (each a conjunction of two
/// independent site facts, never a single trait), body-shape proofs, and the
/// anchor/signature evidence when a producer stated it. Shape and counts
/// only — which role they name is decided by the shared kind-first cascade
/// in <see cref="EvidenceResolver"/>, never by the producer. A counter left
/// at zero means the evidence was not observed or not stated; the cascade
/// declines on the missing leg instead of assuming it. Provenance carries
/// the target's dense ordinal as its instruction index (the differ key for
/// this family) and the target address.
/// </summary>
public sealed record HelperFact(int Id, FactProvenance Provenance, int Sites)
{
    /// <summary>Sites where the result value is consumed after the call.</summary>
    public int ResultUsedSites { get; init; }
    /// <summary>Sites immediately followed by a trap instruction.</summary>
    public int TrapFollowedSites { get; init; }
    /// <summary>Sites immediately followed by an int3 padding/trap marker.</summary>
    public int Int3FollowedSites { get; init; }
    /// <summary>Sites where argument 0 was set immediately before the call.</summary>
    public int Arg0SetSites { get; init; }
    /// <summary>Sites where argument 0 is the content of a type-info slot.</summary>
    public int Arg0TypeInfoSites { get; init; }
    /// <summary>Sites where argument 1 is the content of a type-info slot.</summary>
    public int Arg1TypeInfoSites { get; init; }
    /// <summary>Sites where argument 0 is the address of a metadata usage slot.</summary>
    public int Arg0UsageAddressSites { get; init; }
    /// <summary>Sites where argument 0 is a string-literal value.</summary>
    public int Arg0StringLiteralSites { get; init; }
    /// <summary>Sites where argument 0 is a runtime-type descriptor value.</summary>
    public int Arg0RuntimeTypeSites { get; init; }
    /// <summary>Sites where argument 1 is a constant.</summary>
    public int Arg1ConstantSites { get; init; }
    /// <summary>Sites with the store-then-address write-barrier call shape.</summary>
    public int WriteBarrierShapeSites { get; init; }
    /// <summary>Sites with the zeroing memory-set call shape.</summary>
    public int MemZeroShapeSites { get; init; }
    /// <summary>Sites where an init-flag write follows the call.</summary>
    public int InitFlagWriteFollowedSites { get; init; }
    /// <summary>Sites where the result is consumed at class-descriptor offsets.</summary>
    public int ResultClassUseSites { get; init; }
    /// <summary>Sites where the result is immediately called through.</summary>
    public int ResultIndirectCallSites { get; init; }
    /// <summary>Use-pattern sites: type-info argument 0 constructed by a same-class constructor.</summary>
    public int AllocatorPatternSites { get; init; }
    /// <summary>Use-pattern sites: a null check branches to this call followed by a trap.</summary>
    public int GuardNullPatternSites { get; init; }
    /// <summary>Use-pattern sites: a bounds check branches to this call followed by a trap.</summary>
    public int GuardBoundsPatternSites { get; init; }
    /// <summary>Use-pattern sites: member-name argument 0, result tested or cached.</summary>
    public int ResolverPatternSites { get; init; }
    /// <summary>Use-pattern sites: argument 0 is the address of a metadata slot.</summary>
    public int SlotAddressPatternSites { get; init; }
    /// <summary>Body proof: returns the object itself or null (type-test shape).</summary>
    public bool IsInstBody { get; init; }
    /// <summary>Body proof: class-initialisation gate jumping to the anchored implementation.</summary>
    public bool ClassInitGateBody { get; init; }
    /// <summary>Body proof: no return path.</summary>
    public bool NeverReturnsBody { get; init; }
    /// <summary>
    /// An exact body-pattern proof in the current classification chain named
    /// this target before trait scoring. The role itself is not stated: the
    /// cascade must decline on that leg until the pattern proofs become
    /// fact producers, and the differ counts the gap by role.
    /// </summary>
    public bool ChainProven { get; init; }
    /// <summary>Role named by an export/thunk anchor, when one reaches this target.</summary>
    public string? AnchorRole { get; init; }
    /// <summary>Role named by an exact signature-pattern match, when one was stated.</summary>
    public string? SignatureRole { get; init; }
    /// <summary>Signature patterns of two or more roles matched this target.</summary>
    public bool SignatureAmbiguous { get; init; }
    /// <summary>Share of sites whose result feeds a raise helper (0 when unstated).</summary>
    public double NextCallRaiseRatio { get; init; }
}

/// <summary>The compare shape behind a guard, as a fact rather than an emitted branch.</summary>
public enum GuardCompareKind
{
    NullTest,
    KlassCompare,
    BoundsCompare,
    InitFlagTest,
    ValueCompare,
    Unknown,
}

/// <summary>
/// One guard: a compare plus branch polarity and the cold-block target. The
/// lifter states the shape; whether it elides as runtime plumbing or emits as
/// a managed check is a shared decision, not a decoder decision.
/// </summary>
public sealed record GuardFact(
    int Id,
    FactProvenance Provenance,
    GuardCompareKind Compare,
    bool BranchWhenTrue,
    ulong? ColdTargetAddress = null);

/// <summary>Exception-region shape stated from unwind data.</summary>
public enum RegionKind
{
    Try,
    Catch,
    Finally,
    Filter,
}

/// <summary>One exception region extent, in instruction-index space of its method.</summary>
public sealed record RegionFact(
    int Id,
    FactProvenance Provenance,
    RegionKind Kind,
    int StartInstructionIndex,
    int EndInstructionIndex);

/// <summary>
/// The legs one elision or naming decision used. A missing leg means decline:
/// residue stays visible with the missing evidence named. This is the
/// decline-on-ambiguity discipline as data instead of control flow scattered
/// through architecture code.
/// </summary>
public sealed record ProofObligation(
    string Decision,
    FactProvenance Provenance,
    IReadOnlyList<string> LegsPresent,
    IReadOnlyList<string> LegsMissing)
{
    /// <summary>True only when every leg the decision needs is present.</summary>
    public bool IsSatisfied => LegsMissing.Count == 0;
}

/// <summary>
/// Append-only fact store for one method. Facts are added in instruction
/// order by a decoder; ids are dense per fact kind and assigned on append, so
/// two runs over the same body produce identical graphs (determinism).
/// </summary>
public sealed class EvidenceGraph
{
    private readonly List<ValueFact> _values = [];
    private readonly List<PlaceFact> _places = [];
    private readonly List<CallFact> _calls = [];
    private readonly List<HelperFact> _helpers = [];
    private readonly List<GuardFact> _guards = [];
    private readonly List<RegionFact> _regions = [];
    private readonly List<ProofObligation> _obligations = [];

    public IReadOnlyList<ValueFact> Values => _values;
    public IReadOnlyList<PlaceFact> Places => _places;
    public IReadOnlyList<CallFact> Calls => _calls;
    public IReadOnlyList<HelperFact> Helpers => _helpers;
    public IReadOnlyList<GuardFact> Guards => _guards;
    public IReadOnlyList<RegionFact> Regions => _regions;
    public IReadOnlyList<ProofObligation> Obligations => _obligations;

    public int FactCount =>
        _values.Count + _places.Count + _calls.Count + _helpers.Count
        + _guards.Count + _regions.Count;

    public ValueFact AddValue(FactProvenance provenance, int widthBytes, ValueDefinitionKind definition,
        ulong? constant = null, ulong? demandedBitsMask = null, string? undefinedReason = null)
    {
        var fact = new ValueFact(_values.Count, provenance, widthBytes, definition,
            constant, demandedBitsMask, undefinedReason);
        _values.Add(fact);
        return fact;
    }

    public PlaceFact AddPlace(FactProvenance provenance, int? baseValueId, long offset, int widthBytes,
        PlaceAccessKind access, ulong? absoluteAddress = null,
        bool signExtended = false, bool zeroExtended = false,
        PlaceBaseKind baseKind = PlaceBaseKind.Unknown,
        int? indexValueId = null, int indexScale = 1, bool hasIndex = false)
    {
        var fact = new PlaceFact(_places.Count, provenance, baseValueId, offset, widthBytes,
            access, absoluteAddress, signExtended, zeroExtended,
            baseKind, indexValueId, indexScale, hasIndex);
        _places.Add(fact);
        return fact;
    }

    public CallFact AddCall(FactProvenance provenance, CallTargetEvidenceKind targetKind,
        ulong? targetAddress = null, IReadOnlyList<int>? argumentValueIds = null,
        int? resultValueId = null, bool noreturnProven = false,
        long? slotOffset = null, int? baseValueId = null,
        int? indexValueId = null, int? targetValueId = null)
    {
        var fact = new CallFact(_calls.Count, provenance, targetKind, targetAddress,
            argumentValueIds, resultValueId, noreturnProven,
            slotOffset, baseValueId, indexValueId, targetValueId);
        _calls.Add(fact);
        return fact;
    }

    /// <summary>
    /// Appends one helper fact, assigning its dense id; the id the caller
    /// constructed it with is replaced, so producers state evidence only.
    /// </summary>
    public HelperFact AddHelper(HelperFact fact)
    {
        var stored = fact with { Id = _helpers.Count };
        _helpers.Add(stored);
        return stored;
    }

    public GuardFact AddGuard(FactProvenance provenance, GuardCompareKind compare,
        bool branchWhenTrue, ulong? coldTargetAddress = null)
    {
        var fact = new GuardFact(_guards.Count, provenance, compare, branchWhenTrue, coldTargetAddress);
        _guards.Add(fact);
        return fact;
    }

    public RegionFact AddRegion(FactProvenance provenance, RegionKind kind,
        int startInstructionIndex, int endInstructionIndex)
    {
        var fact = new RegionFact(_regions.Count, provenance, kind,
            startInstructionIndex, endInstructionIndex);
        _regions.Add(fact);
        return fact;
    }

    public void AddObligation(ProofObligation obligation) => _obligations.Add(obligation);

    /// <summary>
    /// Instruction indices carrying at least one fact. Compared against the
    /// provenance ledger's accounted count by the shadow differ: an instruction
    /// with no fact is a schema or decoder gap, stated as a count, never hidden.
    /// Helper facts are per-target, not per-instruction, and never mark coverage.
    /// </summary>
    public int CoveredInstructionCount(int instructionCount)
    {
        if (instructionCount <= 0) return 0;
        var covered = new bool[instructionCount];
        foreach (var fact in _values) Mark(covered, fact.Provenance.InstructionIndex);
        foreach (var fact in _places) Mark(covered, fact.Provenance.InstructionIndex);
        foreach (var fact in _calls) Mark(covered, fact.Provenance.InstructionIndex);
        foreach (var fact in _guards) Mark(covered, fact.Provenance.InstructionIndex);
        foreach (var fact in _regions) Mark(covered, fact.Provenance.InstructionIndex);
        var count = 0;
        foreach (var flag in covered)
            if (flag) count++;
        return count;

        static void Mark(bool[] covered, int index)
        {
            if ((uint)index < (uint)covered.Length) covered[index] = true;
        }
    }
}
