using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Struct-typed stack slots (hidden return buffers, by-reference struct arguments), keyed by canonical offset.</summary>
public sealed class StructSlotTable(RegisterTracker regs)
{
    private readonly Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)> _slots = [];
    private readonly Dictionary<NativeBlock, Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)>> _exitSlots = [];
    private readonly HashSet<long> _pathTouched = [];
    private readonly Dictionary<NativeBlock, HashSet<long>> _exitTouched = [];
    private readonly Dictionary<long, Dictionary<TypeSignature, CilLocalVariable>> _firstLocalsBySlot = [];

    public bool TryFind(long key, out CilLocalVariable local, out long fieldOffset) =>
        TryFind(key, out local, out fieldOffset, out _);

    internal bool Overlaps(long key, int size) =>
        _slots.Any(slot => slot.Key < key + size && key < slot.Key + Math.Max(1, slot.Value.Size));

    public bool TryFind(long key, out CilLocalVariable local, out long fieldOffset, out bool isMutableLvalue)
    {
        foreach (var (k, v) in _slots)
        {
            if (key >= k && key < k + Math.Max(1, v.Size))
            {
                local = v.Local;
                fieldOffset = key - k;
                isMutableLvalue = v.IsMutableLvalue;
                return true;
            }
        }
        local = null!;
        fieldOffset = 0;
        isMutableLvalue = false;
        return false;
    }

    /// <summary>
    /// A join where the slot binding did not survive the merge but every
    /// bound predecessor agrees on the slot's type and size. Arms lists
    /// every lifted predecessor; a null local is an arm that reached the
    /// join without a binding, whose slot contents the caller must prove
    /// from that arm's exit record before a phi copy can bind the slot.
    /// </summary>
    internal sealed record PhiCandidate(long Key, int Size, TypeSignature Type, bool AnyMutable,
        IReadOnlyList<(NativeBlock Pred, CilLocalVariable? Local, bool Touched)> Arms);

    private readonly List<PhiCandidate> _pendingPhiCandidates = [];

    internal IReadOnlyList<PhiCandidate> PendingPhiCandidates => _pendingPhiCandidates;

    /// <summary>Binds the slot to a phi-copy local proven at a join.</summary>
    internal void BindPhi(long key, CilLocalVariable local, int size, bool isMutableLvalue)
    {
        _slots[key] = (local, size, isMutableLvalue);
        _pathTouched.Add(key);
    }

    public void SaveExit(NativeBlock block)
    {
        _exitSlots[block] = new Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)>(_slots);
        _exitTouched[block] = [.. _pathTouched];
    }

    public void EnterBlock(NativeBlock block, bool isEntry)
    {
        _slots.Clear();
        _pathTouched.Clear();
        _pendingPhiCandidates.Clear();
        if (isEntry) return;

        var liftedPreds = block.Predecessors.Where(_exitSlots.ContainsKey).ToList();
        if (liftedPreds.Count == 0) return;

        foreach (var p in liftedPreds)
            if (_exitTouched.TryGetValue(p, out var touched))
                _pathTouched.UnionWith(touched);

        foreach (var k in liftedPreds.SelectMany(p => _exitSlots[p].Keys).Distinct())
        {
            var v = liftedPreds.Select(p => _exitSlots[p].GetValueOrDefault(k))
                .First(x => x.Local is not null);
            if (liftedPreds.All(p => _exitSlots[p].TryGetValue(k, out var pv)
                && pv.Local == v.Local && pv.Size == v.Size && pv.IsMutableLvalue == v.IsMutableLvalue))
                _slots[k] = v;
            else
            {
                // Phi-copy candidate: every bound arm agrees on type and
                // size, so the only missing proof is each unbound arm's
                // slot contents (or a copy from each bound arm's local).
                var bound = liftedPreds
                    .Where(p => _exitSlots[p].ContainsKey(k))
                    .Select(p => _exitSlots[p][k]).ToList();
                if (bound.All(b => b.Size == v.Size
                        && SignatureComparer.Default.Equals(b.Local.VariableType, v.Local.VariableType)))
                    _pendingPhiCandidates.Add(new PhiCandidate(k, v.Size, v.Local.VariableType,
                        bound.Any(b => b.IsMutableLvalue),
                        liftedPreds.Select(p => (p,
                            _exitSlots[p].TryGetValue(k, out var pv) ? pv.Local : null,
                            _exitTouched.TryGetValue(p, out var touched) && touched.Contains(k))).ToList()));
                if (Diagnostics.ShapeCounters.Enabled)
                {
                    var present = liftedPreds.Count(p => _exitSlots[p].ContainsKey(k));
                    var sameLocal = liftedPreds.Count(p => _exitSlots[p].TryGetValue(k, out var pv)
                        && pv.Local == v.Local);
                    var sameType = liftedPreds.Count(p => _exitSlots[p].TryGetValue(k, out var pv)
                        && SignatureComparer.Default.Equals(pv.Local.VariableType, v.Local.VariableType)
                        && pv.Size == v.Size);
                    Diagnostics.ShapeCounters.Hit(
                        $"struct-slot-merge-decline:preds{Math.Min(block.Predecessors.Count, 8)}"
                        + $":lifted{Math.Min(liftedPreds.Count, 8)}:present{present}"
                        + $":samelocal{sameLocal}:sametype{sameType}:size{v.Size}"
                        + $":mutable{(v.IsMutableLvalue ? "yes" : "no")}"
                        + $":reachable{(block.IsEntryReachable ? "yes" : "no")}");
                }
            }
        }
        _pendingPhiCandidates.Sort((a, b) => a.Key.CompareTo(b.Key));
    }

    /// <summary>Unbinds any struct local covering <paramref name="key"/> (the slot is being rebuilt piecewise).</summary>
    public void Forget(long key)
    {
        foreach (var k in _slots.Where(e => key >= e.Key && key < e.Key + Math.Max(1, e.Value.Size)).Select(e => e.Key).ToList())
        {
            _slots.Remove(k);
            _pathTouched.Add(k);
        }
    }

    /// <summary>Unbinds every struct local whose byte range overlaps <c>[key, key + size)</c>.</summary>
    public void ForgetRange(long key, int size)
    {
        if (size <= 0) return;
        foreach (var k in _slots.Where(e => e.Key < key + size && key < e.Key + Math.Max(1, e.Value.Size)).Select(e => e.Key).ToList())
        {
            _slots.Remove(k);
            _pathTouched.Add(k);
        }
    }

    internal bool TryGetExact(long key, out CilLocalVariable local, out int size, out bool isMutableLvalue)
    {
        if (_slots.TryGetValue(key, out var v))
        {
            local = v.Local;
            size = v.Size;
            isMutableLvalue = v.IsMutableLvalue;
            return true;
        }
        local = null!;
        size = 0;
        isMutableLvalue = false;
        return false;
    }

    internal bool TryGetExitLocal(NativeBlock pred, long key, out CilLocalVariable local, out int size)
    {
        if (_exitSlots.TryGetValue(pred, out var map) && map.TryGetValue(key, out var v))
        {
            local = v.Local;
            size = v.Size;
            return true;
        }
        local = null!;
        size = 0;
        return false;
    }

    /// <summary>
    /// Gets or creates the struct local for <paramref name="key"/>. For mutable by-reference (<c>out</c>/<c>ref</c>) slots,
    /// sibling paths that did not touch the slot on a shared ancestor reuse one local so post-branch joins see the merged
    /// value; rvalue temporaries and subsequent overwrites on the same path always allocate a fresh local.
    /// </summary>
    public CilLocalVariable GetOrCreate(long key, TypeSignature type, int size, bool isMutableLvalue = false)
    {
        var local = isMutableLvalue ? GetOrCreateMutableLocal(key, type) : regs.NewLocal(type);
        _slots[key] = (local, size, isMutableLvalue);
        _pathTouched.Add(key);
        return local;
    }

    /// <summary>
    /// Binds a slot to a fresh copy local that field stores may mutate
    /// in place: the copy is the slot's place, so a scalar field store
    /// into the slot updates the bound local and the binding survives
    /// joins instead of being forgotten. Fresh every time — a reused
    /// local could alias a sibling path's copy.
    /// </summary>
    public CilLocalVariable BindCopy(long key, TypeSignature type, int size)
    {
        var local = regs.NewLocal(type);
        _slots[key] = (local, size, true);
        _pathTouched.Add(key);
        return local;
    }

    private CilLocalVariable GetOrCreateMutableLocal(long key, TypeSignature type)
    {
        if (!_firstLocalsBySlot.TryGetValue(key, out var locals))
            _firstLocalsBySlot[key] = locals = new(SignatureComparer.Default);
        if (!_pathTouched.Contains(key) && locals.TryGetValue(type, out var shared)) return shared;
        var local = regs.NewLocal(type);
        locals.TryAdd(type, local);
        return local;
    }
}
