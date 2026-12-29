using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal enum Arm64HelperKind { Unknown, NoReturn, WriteBarrier, ClassInit, ObjectNew, ArrayCheck, Unbox, MathfRoundToInt, Vector3Distance, Cast, IsInst, NullCheck, ArrayElementStore, AtomicExchangeRef }

internal sealed partial class Arm64BlockTranslator
{
    private readonly NativeSymbolizer _sym;
    private readonly StubAssemblyBuilder _stubs;
    private readonly ModuleDefinition _module;
    private readonly MethodDefinition _method;
    private readonly MethodShape _shape;
    private readonly MemoryResolver _mem;
    private readonly CilMethodBody _body;
    private readonly CorLibTypeFactory _f;
    private readonly Runtime.RuntimeHelperMap? _helpers;
    private readonly Func<ulong, DiagnosticLocation> _loc;
    private readonly IDiagnosticSink _sink;
    private readonly List<string> _notes;
    private readonly ulong _funcStart, _funcEnd;
    private readonly ConcurrentDictionary<ulong, Arm64HelperKind> _helperCache;
    private readonly IReadOnlyDictionary<ulong, string>? _symbolNames;
    private readonly Dictionary<int, Expr> _regs = [];
    private readonly Dictionary<long, Expr> _slots = [];
    private readonly Dictionary<long, (CilLocalVariable Local, TypeSignature Type, int Size)> _stackStructs = [];
    private readonly Dictionary<(int Reg, string TypeName), CilLocalVariable> _spillLocals = [];
    private readonly Dictionary<int, (CilLocalVariable Lo, CilLocalVariable Hi)> _spillFloatPairs = [];
    private readonly Dictionary<int, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)> _spillFloat4s = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, Expr>> _exit = [];
    // Marker identity of each live-out register at block exit, by
    // predecessor snapshot: a marker spilled through a local keeps
    // its identity only when every predecessor agrees, and a
    // disagreeing join poisons the local's provenance instead of
    // inheriting whichever predecessor spilled last.
    private readonly Dictionary<Arm64Block, Dictionary<int, MarkerExpr?>> _exitMarkers = [];
    private readonly Dictionary<Arm64Block, (FlagKind Kind, Expr? Left, Expr? Right, Expr? Prior, int Nzcv)> _exitFlags = [];
    // Shared snapshot locals for a flag-consuming successor, and the
    // blocks already entered (a back-edge predecessor cannot snapshot
    // for its header).
    private readonly Dictionary<(Arm64Block Succ, int Side), CilLocalVariable> _flagJoinLocals = [];
    private readonly HashSet<Arm64Block> _enteredBlocks = [];
    private readonly Dictionary<Arm64Block, long> _exitSpDelta = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, CilLocalVariable>> _entryLocals = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryFloatPairs = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)>> _entryFloat4s = [];
    private readonly Dictionary<(Arm64Block Block, int Reg), CilLocalVariable> _joinLocals = [];
    private readonly Dictionary<(Arm64Block Target, Arm64Block Pred), Dictionary<int, Expr>> _edgeZeroFacts = [];
    private readonly Dictionary<int, Expr> _lastRemat = [];
    private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<CilLocalVariable> _gotLocals = [];
    private readonly Dictionary<CilLocalVariable, MarkerExpr> _gotLocalValues = [];
    private readonly HashSet<CilLocalVariable> _derefedRefLocals = [];
    private readonly Dictionary<CilLocalVariable, long> _byRefOffsetBias = [];
    private readonly Dictionary<long, Expr> _copiedStructSources = [];
    // Entry/current block for native reaching-definition proofs, and
    // dynamic stack buffers bound to a generic local by a proven
    // klass-size copy (keyed by the buffer address expression form).
    private Arm64Block? _entryBlock;
    private Arm64Block? _currentBlock;
    private readonly Dictionary<string, (CilLocalVariable Local, TypeSignature Type)> _dynamicBuffers = [];
    // By-reference join/spill locals carrying a dynamic buffer
    // address, keyed by register and buffer identity so two
    // parameters' buffers in one register never share a local.
    private readonly Dictionary<(int Reg, string BufferKey), CilLocalVariable> _bufferAddressLocals = [];
    private readonly Dictionary<int, List<(int Index, string Form, long Value, int Base)>> _nativeRegDefs = [];
    private readonly Dictionary<Arm64Block, (Expr Index, int MaxInc)> _fallthroughBounds = [];
    private (Expr Index, int MaxInc)? _activeBound;
    private readonly HashSet<(long Slot, int RegKey)> _calleeSaveSlots = [];
    private readonly HashSet<(Arm64Block Block, int Reg)> _needsArrayBiasJoin = [];
    private bool _inPrologue;
    private CilLocalVariable? _retBuf;
    private long _spDelta;

    /// <summary>What the current NZCV flags were computed from. Only the conditions each source
    /// determines exactly are modeled; the rest become visible residue instead of a fabricated
    /// unconditional/constant condition.</summary>
    internal enum FlagKind { Unknown, Compare, FloatCompare, Test, ResultSignZero, ResultLogical,
        ConditionalCompare, ConditionalAdd, ConditionalFloatCompare }
    private FlagKind _flagKind;
    private Expr? _flagLeft, _flagRight;
    // Conditional-compare state: the exact prior condition and the
    // NZCV immediate installed when it does not hold.
    private Expr? _flagPrior;
    private int _flagNzcv;
    private ulong[]? _curBlockLiveAfter;
    private int _curBlockStart, _curInsnIdx;
    private List<Arm64Insn>? _curInsns;
    private int _thunkDepth;
    private readonly IcfCrossCallerProfile? _icfProfile;
    private (Expr StoredVal, Expr FieldExpr, Expr? InverseExpr)? _pendingFieldRewrite;
    // Interface klass marker captured at a collapsed diamond call
    // block's entry, before GOT loads or argument moves in the block
    // reuse the compare register.
    private readonly Dictionary<Arm64Block, Expr> _interfaceMarkers = [];
    // Candidate class-initialisation flag loads through an unproven
    // base, keyed by the residue value itself: the base expression
    // and the register it was loaded through. Only the guard-shape
    // proof at the testing branch may promote one to boilerplate.
    private readonly Dictionary<Expr, (Expr Base, int BaseReg)> _initFlagCandidates =
        new(ReferenceEqualityComparer.Instance);
    // Candidate invoker loads: the +0x10 word of a method descriptor
    // is its invoker function pointer (v29+ layout), keyed by the
    // residue value itself so the indirect call that consumes it
    // can re-prove the whole dispatch shape. Any other consumer
    // keeps the visible residue.
    private readonly Dictionary<Expr, MarkerExpr> _invokerCandidates =
        new(ReferenceEqualityComparer.Instance);
    // Locals holding an unresolved native call's integer result:
    // dereferencing one is a field load through a pointer whose
    // identity the call never proved, so it stays residue; the
    // registration only names the provenance honestly.
    private readonly HashSet<CilLocalVariable> _callNativeResultLocals = [];
    // Provenance for the join/address/vector queue: the generic
    // source forms spilled into each join local, float spill locals
    // whose scalar definition zeroed every lane above lane 0, and
    // the call-target class behind each native-call result local.
    // Identity is only ever read from these when every recorded
    // source agrees; a missing or disagreeing source declines.
    private readonly Dictionary<CilLocalVariable, HashSet<string>> _joinLocalSources = [];
    private readonly HashSet<CilLocalVariable> _upperZeroFloatLocals = [];
    // Join successors a packed arm already spilled pair lanes
    // into, by register: a scalar arm of that same join may then
    // spill as the pair (value, 0) instead of a scalar local.
    private readonly HashSet<(Arm64Block Succ, int Reg)> _packedJoinSpills = [];
    private readonly Dictionary<CilLocalVariable, string> _callNativeResultKind = [];

    internal static void Counter(string key)
    {
        if (ShapeCounters.Enabled) ShapeCounters.Hit(key);
    }

    public int Unsupported { get; private set; }
    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    public Arm64BlockTranslator(
        NativeSymbolizer sym, StubAssemblyBuilder stubs, ModuleDefinition module, MethodDefinition method,
        MethodShape shape, MemoryResolver mem, CilMethodBody body, Runtime.RuntimeHelperMap? helpers,
        Func<ulong, DiagnosticLocation> loc, IDiagnosticSink sink, List<string> notes, ulong funcStart, ulong funcEnd,
        ConcurrentDictionary<ulong, Arm64HelperKind>? helperCache = null,
        IReadOnlyDictionary<ulong, string>? symbolNames = null,
        IcfCrossCallerProfile? icfProfile = null,
        List<Arm64HierarchyTypeTest>? typeTests = null)
    {
        _sym = sym; _stubs = stubs; _module = module; _method = method; _shape = shape;
        _mem = mem; _body = body; _f = module.CorLibTypeFactory; _helpers = helpers;
        _loc = loc; _sink = sink; _notes = notes; _funcStart = funcStart; _funcEnd = funcEnd;
        _helperCache = helperCache ?? new();
        _symbolNames = symbolNames;
        _icfProfile = icfProfile;
        foreach (var test in typeTests ?? [])
            _typeTestsByHeaderBranch[test.HeaderBranchIdx] = test;
        _mem.BeforeFieldStored = (ctx, val, fieldExpr) =>
        {
            _pendingFieldRewrite = null;
            var isCompound = val is (BinaryExpr or UnaryExpr or MathCallExpr) && val.Kind == fieldExpr.Kind;
            Expr? exclude = isCompound ? val : null;

            var hasAliasedRead = (_flagLeft is not null && ContainsReadOf(_flagLeft, fieldExpr, exclude))
                || (_flagRight is not null && ContainsReadOf(_flagRight, fieldExpr, exclude))
                || _regs.Any(kv => IsRegLiveAfterCurInsn(kv.Key) && ContainsReadOf(kv.Value, fieldExpr, exclude))
                || _slots.Any(kv => ContainsReadOf(kv.Value, fieldExpr, exclude));
            if (!hasAliasedRead)
            {
                if (isCompound)
                    _pendingFieldRewrite = (val, fieldExpr, null);
                return;
            }

            // Integer `field +/- const`: rewrite remaining reads of `field` to `field -/+ const` after the store (avoids temp locals).
            if (isCompound
                && val is BinaryExpr bin
                && (bin.Op.Code == CilCode.Add || bin.Op.Code == CilCode.Sub)
                && SameFieldRef(bin.Left, fieldExpr)
                && bin.Right is ConstExpr { Value: var delta }
                && fieldExpr.Kind is ValueKind.I4 or ValueKind.I8)
            {
                var invOp = bin.Op.Code == CilCode.Add ? CilOpCodes.Sub : CilOpCodes.Add;
                var inv = new BinaryExpr(invOp, fieldExpr, new ConstExpr(delta, fieldExpr.Kind), fieldExpr.Kind);
                _pendingFieldRewrite = (val, fieldExpr, inv);
                return;
            }

            // General case: snapshot old field value into a local before overwriting the field.
            var snap = NewLocal(TypeFor(fieldExpr));
            fieldExpr.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, snap);
            var snapExpr = new LocalExpr(snap);
            foreach (var k in _regs.Keys.ToList())
            {
                if (IsRegLiveAfterCurInsn(k))
                    _regs[k] = RewriteReadOf(_regs[k], fieldExpr, exclude, snapExpr);
            }
            foreach (var k in _slots.Keys.ToList())
                _slots[k] = RewriteReadOf(_slots[k], fieldExpr, exclude, snapExpr);
            if (_flagLeft is not null) _flagLeft = RewriteReadOf(_flagLeft, fieldExpr, exclude, snapExpr);
            if (_flagRight is not null) _flagRight = RewriteReadOf(_flagRight, fieldExpr, exclude, snapExpr);
            if (isCompound)
                _pendingFieldRewrite = (val, fieldExpr, null);
        };
        _mem.OnFieldStored = (val, fieldExpr) =>
        {
            var pending = _pendingFieldRewrite;
            _pendingFieldRewrite = null;
            var isCompound = val is (BinaryExpr or UnaryExpr or MathCallExpr) && val.Kind == fieldExpr.Kind;
            var invExpr = pending is { } p && ReferenceEquals(p.FieldExpr, fieldExpr) ? p.InverseExpr : null;
            if (!isCompound && invExpr is null) return;

            Expr RewritePost(Expr root) => RewritePostFieldStore(root, isCompound ? val : null, fieldExpr, invExpr);
            foreach (var k in _regs.Keys.ToList())
                _regs[k] = RewritePost(_regs[k]);
            foreach (var k in _slots.Keys.ToList())
                _slots[k] = RewritePost(_slots[k]);
            if (_flagLeft is not null) _flagLeft = RewritePost(_flagLeft);
            if (_flagRight is not null) _flagRight = RewritePost(_flagRight);
        };
    }

    private CilLocalVariable NewLocal(TypeSignature type)
    {
        var l = new CilLocalVariable(type);
        _body.LocalVariables.Add(l);
        return l;
    }

    public void EnterBlock(Arm64Block block, bool isEntry)
    {
        _regs.Clear();
        _flagKind = FlagKind.Unknown;
        _flagLeft = _flagRight = null;
        _inPrologue = false;
        _activeBound = isEntry ? null : _fallthroughBounds.GetValueOrDefault(block);
        _currentBlock = block;
        if (isEntry)
        {
            _entryBlock = block;
            _dynamicBuffers.Clear();
            _nativeRegDefs.Clear();
            InitializeEntry();
            _enteredBlocks.Add(block);
            return;
        }
        _enteredBlocks.Add(block);
        var preds = block.Predecessors;
        RestoreEntryFlags(block);
        if (preds.FirstOrDefault(_exitSpDelta.ContainsKey) is { } predSp)
            _spDelta = _exitSpDelta[predSp];
        var allDone = preds.All(_exit.ContainsKey);
        foreach (var r in block.LiveIn)
        {
            if (preds.Count > 0 && preds.All(p => _edgeZeroFacts.TryGetValue((block, p), out var zmap) && zmap.ContainsKey(r)))
            {
                var zvals = preds.Select(p => _edgeZeroFacts[(block, p)][r]).ToList();
                if (zvals.All(v => SameValue(v, zvals[0])))
                {
                    _regs[r] = zvals[0];
                    continue;
                }
            }
            var values = preds.Where(_exit.ContainsKey).Select(p => _exit[p].GetValueOrDefault(r)).Where(v => v is not null).ToList();
            var predMarkers = allDone && preds.Count > 0
                && preds.All(p => _exitMarkers.TryGetValue(p, out var em) && em.ContainsKey(r))
                ? preds.Select(p => _exitMarkers[p][r]).ToList()
                : null;
            var agreedMarker = predMarkers is null ? null : JoinMarkerDecision(predMarkers);
            if ((r >= 32 || r == 0) && values.Count > 0)
                Counter($"arm64-{(r >= 32 ? "vector" : "arg0")}-join:preds{preds.Count}:values{values.Count}"
                    + $":alldone={(allDone ? "yes" : "no")}"
                    + $":forms={string.Join("+", values.Select(v => JoinValueForm(v!)).Order())}");
            if (values.Count > 0 && values.All(v => v is PackedFloatsExpr))
            {
                var pairs = values.Cast<PackedFloatsExpr>().ToList();
                var single = pairs[0].Type ?? _f.Single;
                (CilLocalVariable Lo, CilLocalVariable Hi) pairLocals;
                if (allDone && pairs.All(p => p.Lane0 is LocalExpr && p.Lane1 is LocalExpr)
                    && pairs.Select(p => (((LocalExpr)p.Lane0).Local, ((LocalExpr)p.Lane1).Local)).Distinct().ToList() is [var singlePair])
                    pairLocals = singlePair;
                else
                    pairLocals = SpillFloatPairFor(r, single);
                _regs[r] = new PackedFloatsExpr(new LocalExpr(pairLocals.Lo), new LocalExpr(pairLocals.Hi), single);
                (_entryFloatPairs.TryGetValue(block, out var fpm) ? fpm : _entryFloatPairs[block] = [])[r] = pairLocals;
                continue;
            }
            if (values.Count > 0 && values.All(v => v is PackedFloat4Expr))
            {
                var quads = values.Cast<PackedFloat4Expr>().ToList();
                var single = quads[0].Type ?? _f.Single;
                (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) qLocals;
                if (allDone && quads.All(q => q.Lane0 is LocalExpr && q.Lane1 is LocalExpr && q.Lane2 is LocalExpr && q.Lane3 is LocalExpr)
                    && quads.Select(q => (((LocalExpr)q.Lane0).Local, ((LocalExpr)q.Lane1).Local, ((LocalExpr)q.Lane2).Local, ((LocalExpr)q.Lane3).Local))
                        .Distinct().ToList() is [var singleQuad])
                    qLocals = singleQuad;
                else
                    qLocals = SpillFloat4For(r, single);
                _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(qLocals.L0), new LocalExpr(qLocals.L1),
                    new LocalExpr(qLocals.L2), new LocalExpr(qLocals.L3), single);
                (_entryFloat4s.TryGetValue(block, out var f4m) ? f4m : _entryFloat4s[block] = [])[r] = qLocals;
                continue;
            }
            if (values.Count > 0 && allDone && values.All(v => TryExtractArrayDataBase(v!, _mem.ArrayDataOffset, out var a) && a is LocalExpr)
                && values.Select(v => { TryExtractArrayDataBase(v!, _mem.ArrayDataOffset, out var a); return ((LocalExpr)a!).Local; }).Distinct().ToList() is [var singleArrLocal])
            {
                _regs[r] = new BinaryExpr(CilOpCodes.Add, new LocalExpr(singleArrLocal), new ConstExpr(_mem.ArrayDataOffset, ValueKind.I8), ValueKind.I8);
                continue;
            }
            if (agreedMarker is not null)
            {
                // Every predecessor carries the same marker identity,
                // whether as the marker itself or through a spill
                // local: rematerialise the marker so consumers keep
                // the identity and never read a join local that the
                // marker predecessor could not store into.
                _regs[r] = agreedMarker;
                Counter($"arm64-marker-join:agree:{agreedMarker.Marker}:preds{Math.Min(preds.Count, 8)}");
            }
            else if (values.Count > 0 && values[0] is { } first && IsRematerializable(first)
                && (allDone || !RegisterTracker.IsStorable(first)) && values.All(v => SameValue(v!, first)))
                _regs[r] = first;
            else if (values.All(v => v is LocalExpr) && values.Cast<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var singleLocal])
                _regs[r] = new LocalExpr(singleLocal);
            else if (_joinLocals.TryGetValue((block, r), out var joinLocal))
                _regs[r] = new LocalExpr(joinLocal);
            else if (values.Count > 1 && JoinPhiHelpers.ChooseSlotPhiType(values!, _f, _mem) is { } phiType)
                _regs[r] = new LocalExpr(SpillLocalFor(r, phiType));
            else if (values.FirstOrDefault(v => RegisterTracker.IsStorable(v!)) is { } storable)
                _regs[r] = new LocalExpr(SpillLocalFor(r, TypeFor(storable)));
            else if (_spillLocals.Where(kv => kv.Key.Reg == r).Select(kv => kv.Value).LastOrDefault() is { } existing)
                _regs[r] = new LocalExpr(existing);
            else if (values.Count == 1 && values[0] is { } any && IsRematerializable(any))
                _regs[r] = any;
            else if (values.Count == 0 && r is >= 19 and <= 28 && _lastRemat.TryGetValue(r, out var remat))
                _regs[r] = remat;
            if (agreedMarker is null && predMarkers is not null
                && _regs.TryGetValue(r, out var chosenJoin) && chosenJoin is LocalExpr joinChosenLocal
                && (predMarkers.Any(m => m is not null)
                    || _gotLocalValues.ContainsKey(joinChosenLocal.Local)))
            {
                // Predecessors disagree on marker identity (or none
                // carries one): the join local holds no proven
                // marker, whatever an earlier spill recorded.
                if (_gotLocalValues.Remove(joinChosenLocal.Local))
                    Counter("arm64-marker-join:poison-local");
                else if (predMarkers.Any(m => m is not null))
                    Counter("arm64-marker-join:decline-disagree");
            }
            if (!_regs.ContainsKey(r) && values.Count > 0)
                Counter($"arm64-join-decline:cls={(r >= 32 ? "vector" : r <= 7 ? $"arg{r}" : r is >= 19 and <= 28 ? "callee-saved" : "other")}"
                    + $":preds{preds.Count}:alldone={(allDone ? "yes" : "no")}:values{values.Count}"
                    + $":forms={string.Join("+", values.Select(v => v!.GetType().Name + "/" + v.Kind + "/" + _mem.SpecialTypeCategory(v.Type)).Distinct().Order())}");
            // A join local created by whichever predecessor spilled
            // first can carry a plain integer (or object) type even
            // when every predecessor value proves a reference type:
            // a null arm beside a typed reference arm is the common
            // shape. Retype the local to the proven phi type and
            // rewrite the already-emitted predecessor stores (zero
            // to ldnull, reinterpretation of a proven reference
            // removed or narrowed to a cast), so consumers in this
            // and later blocks see the reference instead of native
            // residue. Any store or prior load the rewrite cannot
            // prove declines and the local keeps its type.
            if (allDone && preds.Count >= 2 && values.Count == preds.Count
                && _regs.TryGetValue(r, out var chosenReg) && chosenReg is LocalExpr chosenLocal
                && (Expr.KindOf(chosenLocal.Local.VariableType) == ValueKind.I8
                    || chosenLocal.Local.VariableType.FullName == "System.Object")
                && JoinPhiHelpers.ChooseSlotPhiType(values!, _f, _mem) is { } joinPhi
                && Expr.KindOf(joinPhi) == ValueKind.Ref
                && !SignatureComparer.Default.Equals(joinPhi, chosenLocal.Local.VariableType))
                TryRetypeJoinLocal(chosenLocal.Local, joinPhi);
            if (_regs.TryGetValue(r, out var bound) && bound is LocalExpr bl)
                (_entryLocals.TryGetValue(block, out var m) ? m : _entryLocals[block] = [])[r] = bl.Local;
        }
    }

    private void InitializeEntry()
    {
        _spDelta = 0;
        _inPrologue = true;
        _calleeSaveSlots.Clear();
        _exitSpDelta.Clear();
        _gotLocals.Clear();
        _gotLocalValues.Clear();
        _derefedRefLocals.Clear();
        _byRefOffsetBias.Clear();
        _copiedStructSources.Clear();
        _fallthroughBounds.Clear();
        _edgeZeroFacts.Clear();
        _entryFloatPairs.Clear();
        _entryFloat4s.Clear();
        _exitFlags.Clear();
        _flagJoinLocals.Clear();
        _enteredBlocks.Clear();
        _spillFloatPairs.Clear();
        _spillFloat4s.Clear();
        _needsArrayBiasJoin.Clear();
        if (!IsHfa(_shape.ReturnType, out _, out _) && _shape.HasReturnBuffer)
        {
            _retBuf = NewLocal(_shape.ReturnType);
            _regs[8] = new AddressExpr(new LocalExpr(_retBuf));
        }
        var entryLayout = Arm64NamedCall.Layout(!_shape.IsStatic,
            _shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        if (!_shape.IsStatic)
        {
            var thisType = _method.DeclaringType!.ToTypeSignature(_shape.DeclaringIsValueType);
            _regs[0] = _shape.DeclaringIsValueType
                ? new AddressExpr(new ThisStructExpr(thisType))
                : new ArgExpr(_method.Parameters.ThisParameter!, thisType);
        }
        for (var i = 0; i < _shape.Parameters.Count && i < _method.Parameters.Count; i++)
        {
            var pt = _shape.Parameters[i];
            var arg = new ArgExpr(_method.Parameters[i], pt);
            var alloc = entryLayout[(_shape.IsStatic ? 0 : 1) + i];
            switch (alloc.Place)
            {
                case Arm64NamedCall.ArgPlace.VReg when IsHfa(pt, out var count, out var isD):
                {
                    var td = _mem.TypeDefOf(pt);
                    for (var c = 0; c < count; c++)
                        _regs[32 + alloc.Index + c] = (td >= 0 ? _mem.StructField(arg, td, c * (isD ? 8 : 4)) : null)
                            ?? new StructChunkExpr(arg, c * (isD ? 8 : 4), isD ? 8 : 4);
                    break;
                }
                case Arm64NamedCall.ArgPlace.VReg:
                    _regs[32 + alloc.Index] = arg;
                    break;
                case Arm64NamedCall.ArgPlace.XReg:
                    _regs[alloc.Index] = Expr.KindOf(pt) == ValueKind.Struct && _mem.ValueSize(pt) > 16
                        ? new AddressExpr(arg) : arg;
                    if (Expr.KindOf(pt) == ValueKind.Struct && _mem.ValueSize(pt) is > 8 and <= 16
                        && alloc.Index + 1 < 8)
                        _regs[alloc.Index + 1] = new StructChunkExpr(arg, 8, _mem.ValueSize(pt) - 8);
                    break;
                default:
                    // Incoming stack argument at [sp + offset] on entry.
                    _slots[alloc.Index] = arg;
                    break;
            }
        }
        var miAlloc = entryLayout[^1];
        if (miAlloc.Place == Arm64NamedCall.ArgPlace.XReg)
            _regs[miAlloc.Index] = new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method");
        else if (miAlloc.Place == Arm64NamedCall.ArgPlace.Stack)
            _slots[miAlloc.Index] = new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method");
    }

    public void TranslateBlock(EmitContext ctx, List<Arm64Insn> insns, Arm64Block b, Arm64Block? nextInEmit, HashSet<Arm64Block> emitted)
    {
        _curInsns = insns;
        _curBlockLiveAfter = ComputeLiveAfterMap(insns, b);
        _curBlockStart = b.Start;
        if (b.InterfaceCall is { } entryIc && !_interfaceMarkers.ContainsKey(b))
            _interfaceMarkers[b] = GetRegRaw(entryIc.IfaceReg);
        for (var i = b.Start; i < b.End; i++)
        {
            _curInsnIdx = i;
            var item = insns[i];
            var pc = item.Address;
            var ins = item.Ins;
            var isLast = i == b.End - 1;
            var m = ins.Mnemonic;

            // The invoke-data pair load (and the variant's vtable-base
            // add feeding it) are dispatch plumbing proven by the
            // diamond collapse; the managed call replaces them.
            if (b.InterfaceCall is { } ic
                && (pc == ic.SkipLdpVa || (ic.SkipAddVa != 0 && pc == ic.SkipAddVa)))
                continue;

            // The interface-offset count load in a collapsed diamond
            // header is walk plumbing proven by the collapse; the
            // managed call replaces the whole walk.
            if (b.InterfaceRedirect?.InterfaceCall is { CountLoadVa: not 0 } countIc
                && pc == countIc.CountLoadVa)
            {
                Elided++;
                continue;
            }

            // Proven hierarchy type test: the header already emitted the
            // whole test, so the second-stage walk is skipped.
            if (_provenTypeTestSkip.Contains(i))
            {
                if (_provenTypeTestSuccess.TryGetValue(i, out var success))
                    _regs[success.HierReg] = success.Target;
                continue;
            }
            if (_typeTestsByHeaderBranch.TryGetValue(i, out var typeTest)
                && TryEmitHierarchyTypeTest(ctx, b, typeTest, isLast, nextInEmit, emitted))
            {
                if (isLast) return;
                continue;
            }

            if (isLast && b.InterfaceRedirect is { } redir)
            {
                // Capture the interface marker at the diamond header,
                // where the compare register still carries it, before
                // spill/reload or argument marshalling reuse the register.
                if (redir.InterfaceCall is { } redirIc && !_interfaceMarkers.ContainsKey(redir))
                    _interfaceMarkers[redir] = GetRegRaw(redirIc.IfaceReg);
                SpillLiveOut(ctx, b, excludeRegs:
                    redir.InterfaceCall is { CountReg: >= 0 } spillIc
                        ? [spillIc.CountReg] : null);
                if (redir != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, redir.Label);
                return;
            }

            if (isLast && b.Successors.Count == 0 && (m == Arm64Mnemonic.B && ins.OperandCount == 1))
            {
                var target = Arm64Lifter.BranchTarget(pc, ins, 0);
                if (target < _funcStart || target >= _funcEnd)
                {
                    Counter($"arm64-call:tail-b:spDelta{_spDelta}:symbol{(_sym.Map.SymbolAt(target) is null ? "no" : "yes")}");
                    EmitCallTargetCounted(ctx, target, pc);
                    EmitReturn(ctx);
                    return;
                }
                // Internal unconditional jump to a pruned trap block
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                return;
            }

            if (m == Arm64Mnemonic.RET)
            {
                EmitReturn(ctx);
                return;
            }

            if (isLast && m == Arm64Mnemonic.BR && b.JumpTable is { } jt)
            {
                SpillLiveOut(ctx, b, branchReadReg: jt.IndexReg);
                Expr.EmitAs(ctx, GetRegRaw(jt.IndexReg), _f.Int32);
                Arm64Block? defBlock = jt.DefaultTargetVa != 0
                    ? b.Successors.FirstOrDefault(s => s.Va == jt.DefaultTargetVa && emitted.Contains(s))
                    : null;
                var labels = new CilInstructionLabel[jt.Targets.Length];
                CilInstructionLabel? fallbackLabel = null;
                for (var ti = 0; ti < jt.Targets.Length; ti++)
                {
                    var tb = b.Successors.FirstOrDefault(s => s.Va == jt.Targets[ti] && emitted.Contains(s)) ?? defBlock;
                    if (tb is null)
                    {
                        fallbackLabel ??= new CilInstructionLabel();
                        labels[ti] = fallbackLabel;
                    }
                    else
                    {
                        labels[ti] = tb.Label;
                    }
                }
                ctx.IL.Add(CilOpCodes.Switch, labels);
                if (defBlock is not null)
                {
                    if (fallbackLabel is not null)
                        fallbackLabel.Instruction = ctx.IL.Add(CilOpCodes.Br, defBlock.Label);
                    else if (defBlock != nextInEmit)
                        ctx.IL.Add(CilOpCodes.Br, defBlock.Label);
                }
                else
                {
                    if (fallbackLabel is not null)
                        fallbackLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    EmitDefaultReturn(ctx);
                }
                return;
            }

            if (isLast && b.Successors.Count == 0 && m == Arm64Mnemonic.BR)
            {
                var targetExpr = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                Counter($"arm64-call:tail-br:spDelta{_spDelta}:expr{targetExpr.GetType().Name}{(targetExpr is MarkerExpr tbm ? "/" + tbm.Marker : "")}{(targetExpr is FieldExpr tbf ? "/" + tbf.Field?.Name : "")}");
                // A collapsed interface diamond ending in a tail branch
                // is the same proven dispatch as the blr form; the
                // managed call's result is this method's result.
                if (TryEmitInterfaceDiamondCall(ctx, b,
                        Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0))))
                {
                    EmitReturn(ctx);
                    return;
                }
                if (TryEmitVTableCall(ctx, targetExpr, b.Predecessors.Count > 1)
                    || TryEmitDelegateCall(ctx, targetExpr)
                    || TryEmitMethodPointerCall(ctx, targetExpr))
                {
                    EmitReturn(ctx);
                    return;
                }
                // An unproven tail branch is visible residue, never a
                // silent elision: the callee identity was not established.
                Counter($"arm64-call:tail-br:unresolved:frame{(Arm64NamedCall.TailFrameRestored(_spDelta) ? "restored" : "open")}");
                Unresolved++;
                ctx.IL.Add(CilOpCodes.Ldstr, $"arm64_tail_indirect@{pc - _sym.Registration.Reader.ImageBase:X}");
                EmitFourCallNativeArgs(ctx);
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                ctx.IL.Add(CilOpCodes.Pop);
                EmitReturn(ctx);
                return;
            }

            if (m == Arm64Mnemonic.B && ins.OperandCount == 1)
            {
                SpillLiveOut(ctx, b);
                if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
                else if (b.Successors.Count == 0)
                {
                    ctx.IL.Add(CilOpCodes.Ldnull);
                    ctx.IL.Add(CilOpCodes.Throw);
                }
                return;
            }

            if (isLast && TryEmitBranch(ctx, b, ins, pc, nextInEmit, emitted))
                return;

            // Elided trap branch inside a multi-instruction sequence (not ending the block): ignore
            if (IsBranch(ins))
            {
                Elided++;
                continue;
            }

            TranslateInstruction(ctx, pc, ins, b);
            if (ctx.IL.Count > 0 && ctx.IL[^1].OpCode.Code == CilCode.Throw)
                return;
        }
        SpillLiveOut(ctx, b);
        if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
            ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
    }

    // Only whole-pointer equality tests are initialisation guards;
    // ordering or sign tests on the context pointer are real values.
    internal static bool IsRgctxGuardCondition(Arm64ConditionalKind condition) =>
        condition is Arm64ConditionalKind.EQ or Arm64ConditionalKind.NE;

    private bool TryEmitBranch(EmitContext ctx, Arm64Block b, in Arm64Instruction ins, ulong pc, Arm64Block? nextInEmit, HashSet<Arm64Block> emitted)
    {
        var m = ins.Mnemonic;
        if (!IsBranch(ins)) return false;

        Arm64Block? fallthrough = b.Successors.Count >= 1 && b.Successors[^1] != null ? b.Successors.FirstOrDefault(s => s.Va == pc + 4) ?? (b.Successors.Count > 1 ? b.Successors[1] : null) : null;
        if (fallthrough is not null && !emitted.Contains(fallthrough)) fallthrough = null;
        ulong targetVa = m == Arm64Mnemonic.TBZ || m == Arm64Mnemonic.TBNZ
            ? Arm64Lifter.BranchTarget(pc, ins, 2)
            : Arm64Lifter.BranchTarget(pc, ins, 1);
        Arm64Block? target = b.Successors.FirstOrDefault(s => s.Va == targetVa);
        if (target is not null && !emitted.Contains(target)) target = null;

        // A generic-context data pointer is runtime initialisation
        // state, not a managed value: the context is present whenever
        // the managed body runs, so a zero test on it is the same
        // initialisation guard as the method-initialised flag and the
        // already-initialised edge is the managed path. Bit tests on
        // the pointer decline; only whole-pointer zero tests elide.
        if (!EnvSwitches.IsOn(EnvSwitches.NoArm64RgctxGuard)
            && m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
            && GetReg((Arm64RegisterOperand)ins.GetOperand(0))
                is MarkerExpr { Marker: MarkerKind.RgctxData })
        {
            Elided++;
            Counter("arm64-rgctx-guard:cbz");
            SpillLiveOut(ctx, b);
            var dest = m == Arm64Mnemonic.CBZ ? fallthrough : target;
            if (dest is not null && dest != nextInEmit)
                ctx.IL.Add(CilOpCodes.Br, dest.Label);
            return true;
        }
        if (!EnvSwitches.IsOn(EnvSwitches.NoArm64RgctxGuard)
            && m == Arm64Mnemonic.B && ins.OperandCount == 2
            && _flagKind == FlagKind.Compare
            && _flagLeft is MarkerExpr { Marker: MarkerKind.RgctxData }
            && _flagRight is ConstExpr { Value: 0 }
            && IsRgctxGuardCondition(((Arm64EnumOperand)ins.GetOperand(0)).AsConditional))
        {
            Elided++;
            Counter("arm64-rgctx-guard:cmp");
            SpillLiveOut(ctx, b);
            var dest = ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional
                == Arm64ConditionalKind.EQ ? fallthrough : target;
            if (dest is not null && dest != nextInEmit)
                ctx.IL.Add(CilOpCodes.Br, dest.Label);
            return true;
        }

        // A candidate initialisation-flag load through an unproven
        // base (a descriptor pointer loaded from a runtime table
        // whose owner identity is not recovered) is boilerplate only
        // when the whole guard shape proves it: the zero edge is a
        // block whose only substantive act is calling the
        // class-initialisation helper with that same base in x0, and
        // the nonzero edge is the managed path. The helper's
        // argument role plus the flag offset together prove the base
        // is a class descriptor; either alone would not, so a real
        // field test at the same offset with any other zero-edge
        // body stays visible residue. On proof the base and test
        // registers are retyped to descriptor/flag markers so their
        // spills carry the proven identity instead of residue.
        if (TryClassInitGuardCandidate(ins, out var guardBase, out var guardBaseReg, out var guardTestReg, out var zeroIsTarget))
        {
            var decline = TryProveClassInitGuard(b, pc, targetVa, zeroIsTarget,
                guardBaseReg, out var why) ? null : why;
            if (decline is not null)
            {
                Counter($"arm64-classinit-guard:decline:{decline}");
            }
            else
            {
                Counter("arm64-classinit-guard:elided");
                Elided++;
                // Retyping an unproven base to a descriptor marker
                // carries the proven identity into spills; a base
                // that already carries identity (a descriptor load
                // or address arithmetic over one) keeps it, since
                // the anonymous marker would lose the owner the
                // following static-field and type-test loads need.
                if (guardBaseReg >= 0 && guardBase is NativeExpr or LocalExpr)
                    _regs[guardBaseReg] = new MarkerExpr(MarkerKind.Klass, -1, "descriptor", guardBase);
                if (guardTestReg >= 0)
                    _regs[guardTestReg] = new MarkerExpr(MarkerKind.InitFlag, -1, "cctor_init");
                SpillLiveOut(ctx, b);
                var dest = zeroIsTarget ? fallthrough : target;
                if (dest is not null && dest != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, dest.Label);
                return true;
            }
        }

        // Guard branches testing s_Il2CppMethodInitialized jump forward over init helpers when already initialized.
        if (m is Arm64Mnemonic.TBNZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.CBZ)
        {
            var testReg = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
            if (testReg is MarkerExpr { Marker: MarkerKind.InitFlag })
            {
                Elided++;
                SpillLiveOut(ctx, b);
                if (m != Arm64Mnemonic.CBZ && target is not null && target != nextInEmit && (target.Va > pc + 4 || m is Arm64Mnemonic.TBNZ or Arm64Mnemonic.CBNZ))
                    ctx.IL.Add(CilOpCodes.Br, target.Label);
                else if (m == Arm64Mnemonic.CBZ && fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
                else if (m != Arm64Mnemonic.CBZ && target is null && fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
                return true;
            }
        }

        if (target is null)
        {
            // Conditional jump to a trap block was pruned from Successors.
            Elided++;
            SpillLiveOut(ctx, b);
            if (fallthrough is not null && fallthrough != nextInEmit) ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            return true;
        }

        var branchReg = m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
            ? Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0))
            : -1;
        SpillLiveOut(ctx, b, branchReadReg: branchReg);
        if (branchReg >= 0 && m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
        {
            var zeroDest = m == Arm64Mnemonic.CBZ ? target : fallthrough;
            if (zeroDest is not null && JoinPhiHelpers.ZeroBranchFact(GetRegRaw(branchReg), isZeroBranch: true) is { } zf)
                (_edgeZeroFacts.TryGetValue((zeroDest, b), out var zmap) ? zmap : _edgeZeroFacts[(zeroDest, b)] = [])[branchReg] = zf;
        }
        Expr? cond = m switch
        {
            Arm64Mnemonic.CBZ => SimplifyCompare(Condition.Eq, GetReg((Arm64RegisterOperand)ins.GetOperand(0)), ZeroLike(GetReg((Arm64RegisterOperand)ins.GetOperand(0)))),
            Arm64Mnemonic.CBNZ => SimplifyCompare(Condition.Ne, GetReg((Arm64RegisterOperand)ins.GetOperand(0)), ZeroLike(GetReg((Arm64RegisterOperand)ins.GetOperand(0)))),
            Arm64Mnemonic.TBZ => BitTestCompare(GetReg((Arm64RegisterOperand)ins.GetOperand(0)), (int)ImmOp(ins, 1), zero: true),
            Arm64Mnemonic.TBNZ => BitTestCompare(GetReg((Arm64RegisterOperand)ins.GetOperand(0)), (int)ImmOp(ins, 1), zero: false),
            Arm64Mnemonic.B when ins.OperandCount == 2 => BuildFlagCompare(((Arm64EnumOperand)ins.GetOperand(0)).AsConditional),
            _ => null,
        };

        if (m == Arm64Mnemonic.B && ins.OperandCount == 2 && fallthrough is not null && fallthrough.Predecessors.Count == 1
            && _flagKind == FlagKind.Compare && _flagLeft is not null && _flagRight is ConstExpr { Value: >= 1 and <= 64 and var bndMax })
        {
            var cc = ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional;
            if (cc is Arm64ConditionalKind.HI or Arm64ConditionalKind.HS)
            {
                var maxInc = cc == Arm64ConditionalKind.HI ? (int)bndMax : (int)bndMax - 1;
                if (maxInc >= 1)
                    _fallthroughBounds[fallthrough] = (_flagLeft, maxInc);
            }
        }

        if (cond is null)
        {
            if (target != nextInEmit) ctx.IL.Add(CilOpCodes.Br, target.Label);
            return true;
        }
        // Inline sealed-type test: exact descriptor equality is isinst.
        if (m == Arm64Mnemonic.B && ins.OperandCount == 2
            && TryResolveExactKlassFlagCompare(
                ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional,
                out var castObj, out var castTarget, out var castEqual))
        {
            new IsInstExpr(castObj, castTarget).Emit(ctx);
            ctx.IL.Add(castEqual ? CilOpCodes.Brtrue : CilOpCodes.Brfalse, target.Label);
            if (fallthrough is not null && fallthrough != nextInEmit)
                ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            return true;
        }
        cond.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brtrue, target.Label);
        if (fallthrough is not null && fallthrough != nextInEmit)
            ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
        return true;
    }

    /// <summary>
    /// Whether this branch tests a candidate initialisation-flag load
    /// against zero, and which edge is the not-initialised (zero)
    /// edge. Both the register test form and the compare-against-zero
    /// form occur; ordering/sign tests on the flag value are real
    /// values and never candidates.
    /// </summary>
    private bool TryClassInitGuardCandidate(in Arm64Instruction ins,
        out Expr baseExpr, out int baseReg, out int testReg, out bool zeroIsTarget)
    {
        baseExpr = null!;
        baseReg = testReg = -1;
        zeroIsTarget = false;
        Expr? tested = null;
        if (ins.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
        {
            if (ins.OperandCount < 1 || ins.GetOperand(0).Kind != Arm64OperandKind.Register)
                return false;
            testReg = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
            tested = GetRegRaw(testReg);
            zeroIsTarget = ins.Mnemonic == Arm64Mnemonic.CBZ;
        }
        else if (ins.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
        {
            // Only the low bit is the initialised flag; any other
            // bit is a real value test and never a candidate.
            if (ins.OperandCount < 2 || ins.GetOperand(0).Kind != Arm64OperandKind.Register
                || ImmOp(ins, 1) != 0)
                return false;
            testReg = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
            tested = GetRegRaw(testReg);
            zeroIsTarget = ins.Mnemonic == Arm64Mnemonic.TBZ;
        }
        else if (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 2
            && _flagKind == FlagKind.Compare && _flagRight is ConstExpr { Value: 0 })
        {
            var cond = ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional;
            if (cond is not (Arm64ConditionalKind.EQ or Arm64ConditionalKind.NE))
                return false;
            tested = _flagLeft;
            zeroIsTarget = cond == Arm64ConditionalKind.EQ;
        }
        else return false;
        while (tested is ConvExpr conv) tested = conv.Operand;
        if (tested is null || !_initFlagCandidates.TryGetValue(tested, out var candidate))
            return false;
        baseExpr = candidate.Base;
        baseReg = candidate.BaseReg;
        return true;
    }

    /// <summary>
    /// The zero edge of a candidate guard is proven initialisation
    /// boilerplate only when its sole substantive act is one call to
    /// the class-initialisation helper with the flag's base register
    /// moved into x0 (or already there), surrounded by nothing but
    /// independent materialisation that writes neither x0 nor the
    /// base. A store, another call, a branch, a reload of x0 from
    /// anywhere else, or a helper of any other kind declines: the
    /// test then stays a real, visible condition.
    /// </summary>
    private Arm64HelperKind ClassifyGuardHelper(ulong va)
    {
        var kind = ClassifyNativeHelper(va);
        if (kind != Arm64HelperKind.Unknown) return kind;
        // The runtime helper map and the anchored export name are the
        // same identity evidence the call emitter elides on; a guard
        // call it would elide as initialisation proves the guard.
        if (_helpers?.KindOf(va) == Runtime.RuntimeHelperKind.ClassInit)
            return Arm64HelperKind.ClassInit;
        var impl = FollowBThunks(_sym.Registration.Reader, va);
        var name = _symbolNames?.GetValueOrDefault(impl)
            ?? _helpers?.ExportNames.GetValueOrDefault(impl)
            ?? _helpers?.ExportNames.GetValueOrDefault(va)
            ?? _symbolNames?.GetValueOrDefault(va);
        if (name is not null
            && (name.Contains("runtime_class_init", StringComparison.OrdinalIgnoreCase)
                || name.Contains("initialize_class", StringComparison.OrdinalIgnoreCase)))
            return Arm64HelperKind.ClassInit;
        return IsClassInitImplShape(_sym.Registration.Reader, impl)
            || IsInitializeClassWrapperShape(_sym.Registration.Reader.Slice(impl, 64))
            ? Arm64HelperKind.ClassInit : kind;
    }

    /// <summary>
    /// The codegen class-initialisation wrapper: preserve the
    /// descriptor in a callee-saved register, call the runtime
    /// initialiser with it still in x0, then test the descriptor's
    /// initialisation-exception handle at +0xD8 and return the
    /// descriptor on the no-exception edge. Every element is
    /// required — a wrapper that does anything else with the
    /// descriptor, tests another offset, or returns another value
    /// is not this helper and declines.
    /// </summary>
    internal static bool IsInitializeClassWrapperShape(ReadOnlySpan<byte> body)
    {
        if (body.Length < 32) return false;
        var words = new uint[8];
        for (var i = 0; i < words.Length; i++)
            words[i] = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(
                body.Slice(i * 4, 4));
        Arm64Instruction Ins(int off) => Arm64Instruction.Decode(words[off / 4]);
        static bool IsReg(Arm64Instruction ins, int operand, int key) =>
            ins.OperandCount > operand
            && ins.GetOperand(operand).Kind == Arm64OperandKind.Register
            && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(operand)) == key;
        // stp x30, x<callee-saved>, [sp, #-16]!
        var save = Ins(0);
        if (save.Mnemonic != Arm64Mnemonic.STP || !IsReg(save, 0, 30)
            || save.OperandCount < 3 || save.GetOperand(1).Kind != Arm64OperandKind.Register)
            return false;
        var saved = Arm64Lifter.RegKey((Arm64RegisterOperand)save.GetOperand(1));
        if (saved is < 19 or > 28) return false;
        // mov x<saved>, x0 ; bl <initialiser>
        var move = Ins(4);
        if (move.Mnemonic != Arm64Mnemonic.MOV || !IsReg(move, 0, saved) || !IsReg(move, 1, 0))
            return false;
        if (Ins(8).Mnemonic != Arm64Mnemonic.BL) return false;
        // ldr x0, [x<saved>, #0xD8] ; cbz/cbnz x0, <cold>
        var load = Ins(12);
        if (load.Mnemonic != Arm64Mnemonic.LDR || !IsReg(load, 0, 0)
            || load.OperandCount < 2 || load.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var acc = ((Arm64MemoryOperand)load.GetOperand(1)).Accessor;
        if (acc.HasIndexRegister || acc.Immediate != 0xD8
            || Arm64Lifter.RawRegKey(acc.BaseRegister) != saved)
            return false;
        var test = Ins(16);
        if (test.Mnemonic is not (Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) || !IsReg(test, 0, 0))
            return false;
        // mov x0, x<saved> ; ldp x30, x<saved>, [sp], #16 ; ret
        var restoreValue = Ins(20);
        if (restoreValue.Mnemonic != Arm64Mnemonic.MOV
            || !IsReg(restoreValue, 0, 0) || !IsReg(restoreValue, 1, saved))
            return false;
        var restore = Ins(24);
        if (restore.Mnemonic != Arm64Mnemonic.LDP || !IsReg(restore, 0, 30)
            || !IsReg(restore, 1, saved))
            return false;
        return Ins(28).Mnemonic == Arm64Mnemonic.RET;
    }

    /// <summary>
    /// Resolve the zero edge to an instruction range and prove its
    /// shape. The range is taken from the instruction stream rather
    /// than the CFG successors: a cold initialisation fallthrough
    /// is pruned from the successors precisely because it is
    /// boilerplate, and a forward skip over the init call is the
    /// commonest guard form. A range another branch can enter in
    /// the middle, a backward zero edge whose block has other
    /// predecessors, or a missing nonzero edge declines.
    /// </summary>
    private bool TryProveClassInitGuard(Arm64Block b, ulong pc, ulong targetVa,
        bool zeroIsTarget, int baseReg, out string decline)
    {
        decline = "shape";
        if (_curInsns is not { } insns) { decline = "no-insns"; return false; }
        var targetBlock = b.Successors.FirstOrDefault(s => s.Va == targetVa);
        var fallBlock = b.Successors.FirstOrDefault(s => s.Va == pc + 4);
        int start, end;
        if (!zeroIsTarget && targetVa > pc + 4)
        {
            // Forward skip: zero edge is the fallthrough range up to
            // the join, whether or not the CFG kept it as a successor.
            if (targetBlock is null) { decline = "no-join"; return false; }
            start = _curInsnIdx + 1;
            end = targetBlock.Start;
            if (start >= end || end - start > 10) { decline = "range"; return false; }
            for (var i = 0; i < insns.Count; i++)
            {
                var other = insns[i].Ins;
                var operand = other.Mnemonic switch
                {
                    Arm64Mnemonic.B when other.OperandCount == 2 => 1,
                    Arm64Mnemonic.B => 0,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => 1,
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => 2,
                    _ => -1,
                };
                if (operand < 0) continue;
                var dest = Arm64Lifter.BranchTarget(insns[i].Address, other, operand);
                if (dest > pc + 4 && dest < targetVa)
                { decline = "mid-entry"; return false; }
            }
        }
        else
        {
            var zeroBlock = zeroIsTarget ? targetBlock : fallBlock;
            var nonzeroBlock = zeroIsTarget ? fallBlock : targetBlock;
            if (zeroBlock is null || nonzeroBlock is null || zeroBlock == nonzeroBlock)
            { decline = "no-edge"; return false; }
            if (zeroBlock.Predecessors.Count != 1)
            { decline = "multi-pred"; return false; }
            if (zeroBlock.IsTrap || zeroBlock.Successors.Count > 1
                || zeroBlock.Successors.Any(s => s.IsTrap))
            { decline = "successor"; return false; }
            start = zeroBlock.Start;
            end = zeroBlock.End;
        }
        return IsClassInitGuardShape(insns, start, end, baseReg,
            ClassifyGuardHelper, out decline);
    }

    /// <summary>
    /// The 64-bit descriptor layout's class-initialisation flag
    /// offsets (finished flag, with layout variants inserting a
    /// field before it), read as one 32-bit value. Any other width
    /// or offset is a different place and never a guard candidate.
    /// </summary>
    internal static bool IsInitFlagLoad(long disp, int size) =>
        size == 4 && disp is 0xE0 or 0xE4 or 0xE8 or 0xEC;

    internal static bool IsClassInitGuardShape(IReadOnlyList<Arm64Insn> insns,
        int start, int end, int baseReg, Func<ulong, Arm64HelperKind> classify,
        out string decline)
    {
        decline = "shape";
        var x0IsBase = baseReg == 0;
        var calls = 0;
        for (var i = start; i < end && i < insns.Count; i++)
        {
            var ins = insns[i].Ins;
            if (ins.Mnemonic == Arm64Mnemonic.BL)
            {
                calls++;
                if (!x0IsBase) { decline = "x0-unproven"; return false; }
                var helperKind = classify(Arm64Lifter.BranchTarget(insns[i].Address, ins, 0));
                if (helperKind != Arm64HelperKind.ClassInit)
                { decline = $"helper-kind:{helperKind}"; return false; }
                continue;
            }
            if (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 1
                && i == end - 1 && calls == 1)
                continue;
            var isBaseMove = ins.OperandCount >= 2
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 0
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == baseReg
                && (ins.Mnemonic == Arm64Mnemonic.MOV
                    // add x0, base, #0 is the same move; any nonzero
                    // displacement passes a different pointer and
                    // declines below as a clobbered x0.
                    || (ins.Mnemonic == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                        && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                        && ImmOp(ins, 2) == 0));
            if (isBaseMove && calls == 0) { x0IsBase = true; continue; }
            if (ins.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVK
                or Arm64Mnemonic.ADRP or Arm64Mnemonic.ADR or Arm64Mnemonic.LDR
                or Arm64Mnemonic.LDP or Arm64Mnemonic.LDUR or Arm64Mnemonic.ADD))
            { decline = $"insn-{ins.Mnemonic}"; return false; }
            var defs = new List<int>(2);
            var reads = new List<int>(4);
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (defs.Contains(baseReg)) { decline = "base-clobbered"; return false; }
            if (defs.Contains(0)) x0IsBase = false;
        }
        if (calls != 1) { decline = $"calls{calls}"; return false; }
        return true;
    }

}
