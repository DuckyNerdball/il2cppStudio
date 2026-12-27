namespace Il2CppStudio.Core.Evidence;

/// <summary>
/// Shared evidence layer, batches 0-2 (schema + shadow mode; batch 1 places, batch 2 calls). Architecture decoders
/// state facts; they never decide managed meaning. Managed meaning is decided
/// once, in shared code, from facts plus metadata — so a mechanism proven on
/// one architecture exists on the others for the cost of a decoder and an ABI
/// table, not a second copy of every identity mechanism.
///
/// Batches 0-2 change no behaviour: the x64 lifter emits facts alongside the
/// current path, shared shadow resolution predicts the decisions later batches
/// will own (places, then calls and dispatch, then guards), and a differ counts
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
    private readonly List<GuardFact> _guards = [];
    private readonly List<RegionFact> _regions = [];
    private readonly List<ProofObligation> _obligations = [];

    public IReadOnlyList<ValueFact> Values => _values;
    public IReadOnlyList<PlaceFact> Places => _places;
    public IReadOnlyList<CallFact> Calls => _calls;
    public IReadOnlyList<GuardFact> Guards => _guards;
    public IReadOnlyList<RegionFact> Regions => _regions;
    public IReadOnlyList<ProofObligation> Obligations => _obligations;

    public int FactCount =>
        _values.Count + _places.Count + _calls.Count + _guards.Count + _regions.Count;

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
