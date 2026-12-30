using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class RegisterTracker
{
    /// <summary>
    /// Spills live-out registers to typed locals so successor blocks observe the same values (one local per register
    /// and type). Stable values are additionally recorded as-is so agreeing successors can re-create them. Must be
    /// called before the block's terminating branch is emitted (CIL stack is empty at every branch).
    /// </summary>
    public void SpillLiveOut(EmitContext ctx, NativeBlock block)
    {
        if (!_currentEntryReachable && _inlinedBlocks.Contains(block) && _exit.ContainsKey(block))
            return;
        Slots?.SaveExit(block);
        _exitRspDelta[block] = RspDelta;
        var exit = _exit[block] = [];
        if (!_exitSpills.TryGetValue(block, out var blockSpills))
            _exitSpills[block] = blockSpills = [];
        // Snapshot any local that will be overwritten during this SpillLiveOut batch before any
        // store runs, when it is read by a packed spill or by a different register's spill expression
        // involved in a dependency cycle. Independent acyclic scalar spills are emitted in
        // topological order (readers before writers) so no extra locals are allocated in the common case.
        var snapshots = PrepareLiveOutSpillOrderAndSnapshots(
            ctx, block, out var orderedLiveOut, out var scalarTargets);
        Expr Snap(Expr expr) => snapshots is null ? expr : SubstituteLocal(expr, snapshots);
        foreach (var r in orderedLiveOut)
        {
            if (!_regs.TryGetValue(r, out var e)) continue;
            exit[r] = e;
            if (e is PackedFloatsExpr pf)
            {
                var single = pf.Type ?? corlib.Single;
                var pair = block.Successors
                    .Select(s => _entryFloatPairs.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var ep) ? ep : default((CilLocalVariable Lo, CilLocalVariable Hi)?))
                    .FirstOrDefault(p => p is not null) ?? SpillFloatPairFor(r, single);
                if (pf.Lane0 is not LocalExpr l0 || l0.Local != pair.Lo)
                {
                    Expr.EmitAs(ctx, Snap(pf.Lane0), pair.Lo.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Lo);
                }
                if (pf.Lane1 is not LocalExpr l1 || l1.Local != pair.Hi)
                {
                    Expr.EmitAs(ctx, Snap(pf.Lane1), pair.Hi.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Hi);
                }
                exit[r] = _regs[r] = new PackedFloatsExpr(new LocalExpr(pair.Lo), new LocalExpr(pair.Hi), single);
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                var single = pf4.Type ?? corlib.Single;
                if (block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null) is { } targetStruct
                    && Expr.KindOf(targetStruct.VariableType) == ValueKind.Struct
                    && Mem is not null && Mem.ValueSize(targetStruct.VariableType) == 16
                    && PackedFloatHelpers.TryStorePackedFloat4ToStructLocal(ctx, Mem, targetStruct,
                        snapshots is null ? pf4 : new PackedFloat4Expr(Snap(pf4.Lane0), Snap(pf4.Lane1), Snap(pf4.Lane2), Snap(pf4.Lane3), single)))
                {
                    exit[r] = _regs[r] = new LocalExpr(targetStruct);
                    continue;
                }
                var quad = block.Successors
                    .Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                        ? eq
                        : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) ?? SpillFloat4For(r, single);
                var srcLanes = new[] { pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3 };
                var dstLocals = new[] { quad.L0, quad.L1, quad.L2, quad.L3 };
                for (var li = 0; li < 4; li++)
                {
                    if (srcLanes[li] is not LocalExpr ll || ll.Local != dstLocals[li])
                    {
                        Expr.EmitAs(ctx, Snap(srcLanes[li]), dstLocals[li].VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, dstLocals[li]);
                    }
                }
                var spilledPf4 = new PackedFloat4Expr(
                    new LocalExpr(quad.L0), new LocalExpr(quad.L1),
                    new LocalExpr(quad.L2), new LocalExpr(quad.L3), single);
                exit[r] = _regs[r] = spilledPf4;
                _exitFloat4s[(block, r)] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null, spilledPf4, quad);
                continue;
            }
            if (e.Kind == ValueKind.Struct && Mem is not null && e.Type is not null && Mem.ValueSize(e.Type) == 16
                && block.Successors.Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                    ? eq
                    : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) is { } entryQuad
                && PackedFloatHelpers.TryStoreStructToFloat4Locals(ctx, Mem, Snap(e), entryQuad))
            {
                exit[r] = _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(entryQuad.L0), new LocalExpr(entryQuad.L1),
                    new LocalExpr(entryQuad.L2), new LocalExpr(entryQuad.L3), corlib.Single);
                continue;
            }
            if (e is PackedIntsExpr pi)
            {
                var pair = block.Successors
                    .Select(s => _entryIntPairs.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var ep) ? ep : default((CilLocalVariable Lo, CilLocalVariable Hi)?))
                    .FirstOrDefault(p => p is not null) ?? SpillIntPairFor(r);
                if (pi.Lo is not LocalExpr l0 || l0.Local != pair.Lo)
                {
                    Expr.EmitAs(ctx, Snap(pi.Lo), pair.Lo.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Lo);
                }
                if (pi.Hi is not LocalExpr l1 || l1.Local != pair.Hi)
                {
                    Expr.EmitAs(ctx, Snap(pi.Hi), pair.Hi.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Hi);
                }
                exit[r] = _regs[r] = new PackedIntsExpr(new LocalExpr(pair.Lo), new LocalExpr(pair.Hi));
                continue;
            }
            if (e is PackedLanesExpr pl || TryProjectPackedZero(block, r, e, out pl))
            {
                var spilledParts = new PackedLane[pl.Parts.Count];
                for (var i = 0; i < pl.Parts.Count; i++)
                {
                    var part = pl.Parts[i];
                    if (!IsStorable(part.Value))
                    {
                        spilledParts[i] = part;
                        continue;
                    }
                    var laneLocal = SpillLaneLocalFor(r, pl.TotalSize, part, SpillType(part.Value));
                    if (part.Value is not LocalExpr plLocal || plLocal.Local != laneLocal)
                    {
                        Expr.EmitAs(ctx, Snap(part.Value), laneLocal.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, laneLocal);
                    }
                    spilledParts[i] = new PackedLane(part.Offset, part.Width, new LocalExpr(laneLocal));
                }
                exit[r] = _regs[r] = new PackedLanesExpr(spilledParts, pl.TotalSize);
                continue;
            }
            // A field-token marker is not storable as itself, but each arm's
            // token materializes exactly as ldtoken into a RuntimeFieldHandle
            // local: differing arms then join on that one local instead of
            // the register going unbound at the merge (the merged
            // InitializeArray handle shape). Unresolvable markers decline
            // and keep the honest residue.
            if (FieldHandleToken(e) is { } fieldRef)
            {
                var handleType = FieldHandleType;
                var handleLocal = block.Successors
                    .Select(succ => _entryLocals.GetValueOrDefault(succ)?.GetValueOrDefault(r))
                    .FirstOrDefault(l => l is not null
                        && SignatureComparer.Default.Equals(l.VariableType, handleType))
                    ?? SpillLocalFor(r, handleType);
                var handleAnchor = ctx.IL.Count > 0 ? ctx.IL[^1] : null;
                ctx.IL.Add(CilOpCodes.Ldtoken, fieldRef);
                var stloc = ctx.IL.Add(CilOpCodes.Stloc, handleLocal);
                if (!blockSpills.TryGetValue(r, out var handleRecs))
                    blockSpills[r] = handleRecs = [];
                handleRecs.Add(new SpillRecord(handleLocal, stloc, handleAnchor, e, ctx.IL));
                RecordSpillOrigin(handleLocal, e);
                exit[r] = new LocalExpr(handleLocal);
                continue;
            }
            if (!IsStorable(e)) { continue; }
            if (e is NewObjExpr { IsMaterialized: false } pendingAlloc
                && !block.Successors.Any(s => _entryLocals.GetValueOrDefault(s)?.ContainsKey(r) == true))
            {
                _pendingNewObjExits[(block, r)] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null, pendingAlloc);
                exit[r] = pendingAlloc;
                continue;
            }
            // A successor lifted earlier (loop header via back edge) already reads a specific local for r: store into
            // that one, even if this value has another width (mov ebx, 1 … add rbx, 2), or the loop never sees updates.
            var local = scalarTargets.TryGetValue(r, out var precomputed)
                ? precomputed
                : block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null)
                    ?? SpillLocalFor(r, SpillType(e));
            var anchor = ctx.IL.Count > 0 ? ctx.IL[^1] : null;
            CilInstruction? stlocInstr = null;
            if (!(e is LocalExpr le && le.Local == local))
            {
                var snapped = Snap(e);
                var emitExpr = snapped;
                if (snapped.Kind == ValueKind.Struct && Expr.KindOf(local.VariableType) is ValueKind.I4 or ValueKind.R4 && Mem is not null
                    && TryExtractFirstField(Mem, snapped, local.VariableType) is { } firstField)
                {
                    emitExpr = firstField;
                }
                Expr.EmitAs(ctx, emitExpr, local.VariableType);
                stlocInstr = ctx.IL.Add(CilOpCodes.Stloc, local);
            }
            if (!blockSpills.TryGetValue(r, out var recList))
                blockSpills[r] = recList = [];
            if (stlocInstr is not null || recList.Count == 0 || recList[^1].Local != local)
            {
                recList.Add(new SpillRecord(local, stlocInstr, anchor, e, ctx.IL));
                RecordSpillOrigin(local, e);
            }
            if (!IsRematerializable(e)) exit[r] = _regs[r] = new LocalExpr(local);
        }
        SaveSlots(ctx, block, snapshots);
    }

    private Dictionary<CilLocalVariable, CilLocalVariable>? PrepareLiveOutSpillOrderAndSnapshots(
        EmitContext ctx,
        NativeBlock block,
        out List<Register> ordered,
        out Dictionary<Register, CilLocalVariable> scalarTargets)
    {
        ordered = [.. block.LiveOut];
        scalarTargets = [];
        if (ordered.Count == 0) return null;

        var scalarIndices = new List<int>();
        var scalarRegs = new List<Register>();
        var scalarExprs = new List<Expr>();
        var scalarLocals = new List<CilLocalVariable>();
        var scalarReads = new List<HashSet<CilLocalVariable>>();
        var overwritten = new HashSet<CilLocalVariable>();
        var nonScalarReads = new HashSet<CilLocalVariable>();
        var writeCountByLocal = new Dictionary<CilLocalVariable, int>();

        for (var idx = 0; idx < ordered.Count; idx++)
        {
            var r = ordered[idx];
            if (!_regs.TryGetValue(r, out var e)) continue;
            if (e is PackedFloatsExpr pf)
            {
                CollectReadLocals(pf.Lane0, nonScalarReads);
                CollectReadLocals(pf.Lane1, nonScalarReads);
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                CollectReadLocals(pf4.Lane0, nonScalarReads);
                CollectReadLocals(pf4.Lane1, nonScalarReads);
                CollectReadLocals(pf4.Lane2, nonScalarReads);
                CollectReadLocals(pf4.Lane3, nonScalarReads);
                continue;
            }
            if (e is PackedIntsExpr pi)
            {
                CollectReadLocals(pi.Lo, nonScalarReads);
                CollectReadLocals(pi.Hi, nonScalarReads);
                continue;
            }
            if (e is PackedLanesExpr pl || TryProjectPackedZero(block, r, e, out pl))
            {
                foreach (var part in pl.Parts)
                    if (IsStorable(part.Value))
                        CollectReadLocals(part.Value, nonScalarReads);
                continue;
            }
            if (e.Kind == ValueKind.Struct && Mem is not null && e.Type is not null && Mem.ValueSize(e.Type) == 16
                && block.Successors.Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                    ? eq : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) is not null)
            {
                CollectReadLocals(e, nonScalarReads);
                continue;
            }
            if (FieldHandleToken(e) is not null || !IsStorable(e)) continue;
            if (e is NewObjExpr { IsMaterialized: false }
                && !block.Successors.Any(s => _entryLocals.GetValueOrDefault(s)?.ContainsKey(r) == true))
                continue;

            var local = block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null)
                ?? SpillLocalFor(r, SpillType(e));
            scalarTargets[r] = local;
            if (e is LocalExpr self && self.Local == local) continue;

            var reads = new HashSet<CilLocalVariable>();
            CollectReadLocals(e, reads);
            scalarIndices.Add(idx);
            scalarRegs.Add(r);
            scalarExprs.Add(e);
            scalarLocals.Add(local);
            scalarReads.Add(reads);
            overwritten.Add(local);
            writeCountByLocal[local] = writeCountByLocal.GetValueOrDefault(local) + 1;
        }

        if (overwritten.Count == 0) return null;

        // Also include any SaveSlots entry-phi store expressions reading an overwritten local.
        foreach (var s in block.Successors)
        {
            if (!_entrySlotLocals.TryGetValue(s, out var entryMap)) continue;
            foreach (var (k, phiLocal) in entryMap)
            {
                if (!_slots.TryGetValue(k, out var val)
                    || HasNativeOrUnstorable(val) && FieldHandleToken(val) is null) continue;
                if (val is LocalExpr le && le.Local == phiLocal) continue;
                if (FieldHandleToken(val) is null
                    && ChooseSlotPhiType([new LocalExpr(phiLocal), val]) is null) continue;
                CollectReadLocals(val, nonScalarReads);
            }
        }

        var needsSnapshot = new HashSet<CilLocalVariable>();
        foreach (var local in overwritten)
        {
            if (nonScalarReads.Contains(local) || writeCountByLocal.GetValueOrDefault(local) > 1)
                needsSnapshot.Add(local);
        }

        // Check whether scalar spills have any read-after-write hazard; if none, keep exact order.
        var n = scalarRegs.Count;
        var hasHazard = false;
        if (n > 1)
        {
            var writtenSoFar = new HashSet<CilLocalVariable>();
            for (var i = 0; i < n; i++)
            {
                if (scalarReads[i].Any(writtenSoFar.Contains))
                {
                    hasHazard = true;
                    break;
                }
                writtenSoFar.Add(scalarLocals[i]);
            }
        }

        if (hasHazard)
        {
            // Order readers before writers: edge j -> i means item j writes a local that item i reads,
            // so item i must be emitted before item j. Any remaining cycle members are snapshotted.
            var emitted = new bool[n];
            var sorted = new List<int>(n);
            for (var pass = 0; pass < n; pass++)
            {
                var picked = -1;
                for (var i = 0; i < n; i++)
                {
                    if (emitted[i]) continue;
                    var blocked = false;
                    for (var j = 0; j < n; j++)
                    {
                        if (j == i || emitted[j]) continue;
                        if (scalarReads[j].Contains(scalarLocals[i]))
                        {
                            blocked = true;
                            break;
                        }
                    }
                    if (!blocked) { picked = i; break; }
                }
                if (picked < 0)
                {
                    // Cycle: snapshot all locals written by unemitted nodes and preserve layout order.
                    for (var i = 0; i < n; i++)
                    {
                        if (emitted[i]) continue;
                        needsSnapshot.Add(scalarLocals[i]);
                        sorted.Add(i);
                        emitted[i] = true;
                    }
                    break;
                }
                sorted.Add(picked);
                emitted[picked] = true;
            }
            // Write the reordered scalar registers back into their slots in `ordered`, leaving
            // non-scalar / unchanged registers in their original relative positions.
            var reordered = new List<Register>(ordered);
            for (var k = 0; k < n; k++)
                reordered[scalarIndices[k]] = scalarRegs[sorted[k]];
            ordered = reordered;
        }

        if (needsSnapshot.Count == 0) return null;

        var snapshots = new Dictionary<CilLocalVariable, CilLocalVariable>();
        foreach (var local in needsSnapshot)
        {
            var snap = NewLocal(local.VariableType);
            ctx.IL.Add(CilOpCodes.Ldloc, local);
            ctx.IL.Add(CilOpCodes.Stloc, snap);
            snapshots[local] = snap;
        }
        return snapshots;
    }

    private static void CollectReadLocals(Expr root, HashSet<CilLocalVariable> result)
    {
        var seen = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
        var stack = new Stack<Expr>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            var cur = stack.Pop();
            if (!seen.Add(cur)) continue;
            if (cur is LocalExpr le)
            {
                result.Add(le.Local);
                continue;
            }
            foreach (var child in cur.Children)
                stack.Push(child);
        }
    }

    private static Expr SubstituteLocal(Expr expr, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> map)
    {
        if (map.Count == 0) return expr;
        return expr switch
        {
            LocalExpr le => map.TryGetValue(le.Local, out var snap) ? new LocalExpr(snap) : le,
            BinaryExpr b => SubstituteBinary(b, map),
            UnaryExpr u => SubstituteUnary(u, map),
            ConvExpr c => SubstituteConv(c, map),
            BitCastExpr bc => SubstituteBitCast(bc, map),
            CompareExpr cmp => SubstituteCompare(cmp, map),
            FieldExpr fe => SubstituteField(fe, map),
            ArrayElementExpr ae => SubstituteArrayElem(ae, map),
            Array2DElementExpr ae2 => SubstituteArray2DElem(ae2, map),
            ArrayLengthExpr al => SubstituteArrayLen(al, map),
            StringCharExpr sc => SubstituteStringChar(sc, map),
            StringLengthExpr sl => SubstituteStringLen(sl, map),
            UnboxExpr ub => SubstituteUnbox(ub, map),
            IndirectExpr ind => SubstituteIndirect(ind, map),
            IndirectStructExpr inds => SubstituteIndirectStruct(inds, map),
            IsInstExpr ii => SubstituteIsInst(ii, map),
            CondSelectExpr cs => SubstituteCondSelect(cs, map),
            MathCallExpr mc => SubstituteMathCall(mc, map),
            BitOperationExpr bo => SubstituteBitOp(bo, map),
            MulHiExpr mh => SubstituteMulHi(mh, map),
            AddressExpr addr => SubstituteAddress(addr, map),
            _ => expr,
        };

        static Expr SubstituteBinary(BinaryExpr b, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var l = SubstituteLocal(b.Left, m);
            var r = SubstituteLocal(b.Right, m);
            return ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right) ? b : new BinaryExpr(b.Op, l, r, b.Kind);
        }
        static Expr SubstituteUnary(UnaryExpr u, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var o = SubstituteLocal(u.Operand, m);
            return ReferenceEquals(o, u.Operand) ? u : new UnaryExpr(u.Op, o);
        }
        static Expr SubstituteConv(ConvExpr c, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var o = SubstituteLocal(c.Operand, m);
            return ReferenceEquals(o, c.Operand) ? c : new ConvExpr(o, c.Type);
        }
        static Expr SubstituteBitCast(BitCastExpr bc, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var o = SubstituteLocal(bc.Operand, m);
            return ReferenceEquals(o, bc.Operand) ? bc : new BitCastExpr(o, bc.Type);
        }
        static Expr SubstituteCompare(CompareExpr cmp, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var l = SubstituteLocal(cmp.Left, m);
            var r = SubstituteLocal(cmp.Right, m);
            return ReferenceEquals(l, cmp.Left) && ReferenceEquals(r, cmp.Right) ? cmp : new CompareExpr(cmp.Condition, l, r);
        }
        static Expr SubstituteField(FieldExpr fe, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var inst = SubstituteLocal(fe.Instance, m);
            return ReferenceEquals(inst, fe.Instance) ? fe : new FieldExpr(inst, fe.Field, fe.Type!);
        }
        static Expr SubstituteArrayElem(ArrayElementExpr ae, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var arr = SubstituteLocal(ae.Array, m);
            var idx = SubstituteLocal(ae.Index, m);
            return ReferenceEquals(arr, ae.Array) && ReferenceEquals(idx, ae.Index) ? ae : new ArrayElementExpr(arr, idx, ae.Type!);
        }
        static Expr SubstituteArray2DElem(Array2DElementExpr ae, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var arr = SubstituteLocal(ae.Array, m);
            var i0 = SubstituteLocal(ae.Index0, m);
            var i1 = SubstituteLocal(ae.Index1, m);
            return ReferenceEquals(arr, ae.Array) && ReferenceEquals(i0, ae.Index0) && ReferenceEquals(i1, ae.Index1) ? ae : new Array2DElementExpr(arr, i0, i1, ae.Type!);
        }
        static Expr SubstituteArrayLen(ArrayLengthExpr al, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var arr = SubstituteLocal(al.Array, m);
            return ReferenceEquals(arr, al.Array) ? al : new ArrayLengthExpr(arr);
        }
        static Expr SubstituteStringChar(StringCharExpr sc, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var str = SubstituteLocal(sc.String, m);
            var idx = SubstituteLocal(sc.Index, m);
            return ReferenceEquals(str, sc.String) && ReferenceEquals(idx, sc.Index) ? sc : new StringCharExpr(str, idx);
        }
        static Expr SubstituteStringLen(StringLengthExpr sl, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var str = SubstituteLocal(sl.String, m);
            return ReferenceEquals(str, sl.String) ? sl : new StringLengthExpr(str);
        }
        static Expr SubstituteUnbox(UnboxExpr ub, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var v = SubstituteLocal(ub.Value, m);
            return ReferenceEquals(v, ub.Value) ? ub : new UnboxExpr(v, ub.Type!);
        }
        static Expr SubstituteIndirect(IndirectExpr ind, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var p = SubstituteLocal(ind.Pointer, m);
            return ReferenceEquals(p, ind.Pointer) ? ind : new IndirectExpr(p, ind.Type!);
        }
        static Expr SubstituteIndirectStruct(IndirectStructExpr inds, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var a = SubstituteLocal(inds.Address, m);
            return ReferenceEquals(a, inds.Address) ? inds : new IndirectStructExpr(inds.Type!, a);
        }
        static Expr SubstituteIsInst(IsInstExpr ii, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var o = SubstituteLocal(ii.Operand, m);
            return ReferenceEquals(o, ii.Operand) ? ii : new IsInstExpr(o, ii.Type!);
        }
        static Expr SubstituteCondSelect(CondSelectExpr cs, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var c = SubstituteLocal(cs.Cond, m);
            var t = SubstituteLocal(cs.TrueVal, m);
            var fl = SubstituteLocal(cs.FalseVal, m);
            return ReferenceEquals(c, cs.Cond) && ReferenceEquals(t, cs.TrueVal) && ReferenceEquals(fl, cs.FalseVal)
                ? cs : new CondSelectExpr(c, t, fl, cs.Type!);
        }
        static Expr SubstituteMathCall(MathCallExpr mc, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var changed = false;
            var newArgs = new Expr[mc.Args.Count];
            for (var i = 0; i < mc.Args.Count; i++)
            {
                newArgs[i] = SubstituteLocal(mc.Args[i], m);
                if (!ReferenceEquals(newArgs[i], mc.Args[i])) changed = true;
            }
            return changed ? new MathCallExpr(mc.Name, mc.Type!, newArgs) { RoundAwayFromZero = mc.RoundAwayFromZero } : mc;
        }
        static Expr SubstituteBitOp(BitOperationExpr bo, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var o = SubstituteLocal(bo.Operand, m);
            return ReferenceEquals(o, bo.Operand) ? bo : new BitOperationExpr(bo.Name, bo.OperandType, bo.Type!, o);
        }
        static Expr SubstituteMulHi(MulHiExpr mh, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var l = SubstituteLocal(mh.Left, m);
            var r = SubstituteLocal(mh.Right, m);
            return ReferenceEquals(l, mh.Left) && ReferenceEquals(r, mh.Right) ? mh : new MulHiExpr(l, r, mh.Signed, mh.Type!);
        }
        static Expr SubstituteAddress(AddressExpr addr, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable> m)
        {
            var t = SubstituteLocal(addr.Target, m);
            return ReferenceEquals(t, addr.Target) ? addr : new AddressExpr(t);
        }
    }

    /// <summary>
    /// Stores current slot values into a successor's entry phi locals. Inline
    /// duplication of a join/loop-header block bypasses the predecessor's
    /// <see cref="SaveSlots"/> (the inlined copy is lifted in place instead of
    /// branching), so without this the phi local keeps its entry value and every
    /// back-edge update to a stack-slot accumulator is lost. A join inlined
    /// before it was ever entered normally has no entry map yet: the first
    /// inlined edge creates it from the current slot state (a local slot
    /// registers itself, a scalar/reference slot mints a phi local and stores
    /// into it here), exactly as <see cref="RestoreSlots"/> would at a normal
    /// entry, so later inlined edges store their own values into the same
    /// locals instead of the downstream body reading the first edge's value
    /// on every path. Shapes a phi local cannot faithfully carry (markers,
    /// packed lanes, struct chunks, native residue) stay unregistered.
    /// </summary>
    // A phi store splices the value's emission into every predecessor, so any
    // native residue or unstorable shape anywhere inside the value — under a
    // bit cast, a field/array load, a math call, any wrapper — would be
    // materialized as an Asm call or a lossy lane read on every path. Walk
    // the whole tree through Expr.Children rather than naming wrapper types
    // here: a wrapper list silently misses the wrappers it forgot. The one
    // exception is an address directly under a load (indirect/field): the
    // address is the load's operand, emitted exactly, not a value the phi
    // local would have to carry.
    private static bool HasNativeOrUnstorable(Expr e)
    {
        var seen = new HashSet<(Expr, bool)>();
        var stack = new Stack<(Expr Value, bool AddressOperand)>();
        stack.Push((e, false));
        while (stack.Count > 0)
        {
            var (value, addressOperand) = stack.Pop();
            // Keyed by operand role too: one shared address node can be a
            // load operand on one use and a bare address value on another.
            if (!seen.Add((value, addressOperand))) continue;
            if (value is NativeExpr or MarkerExpr or PackedFloatsExpr or PackedFloat4Expr
                or PackedIntsExpr or PackedLanesExpr or StructChunkExpr
                or NewObjExpr or StackAddrPlaceholder)
                return true;
            if (value is AddressExpr && !addressOperand)
                return true;
            if (!IsStorable(value) && value is not AddressExpr)
                return true;
            var loadLike = value is IndirectExpr or IndirectStructExpr or FieldExpr;
            foreach (var child in value.Children)
                stack.Push((child, loadLike && child is AddressExpr));
        }
        return false;
    }

    private static bool IsLiveSlotKey(long key, long minKey) => key >= minKey || StackSlotWebMap.IsSplitSlotKey(key);

    internal void EmitEntrySlotPhiStores(EmitContext ctx, NativeBlock target)
    {
        if (!_entrySlotLocals.TryGetValue(target, out var entryMap))
        {
            if (target.Predecessors.Count <= 1) return;
            entryMap = _entrySlotLocals[target] = [];
            foreach (var (k, val) in _slots.Where(kv => IsLiveSlotKey(kv.Key, -RspDelta)).ToList())
            {
                if (val is LocalExpr local)
                {
                    entryMap[k] = local.Local;
                    continue;
                }
                if (FieldHandleToken(val) is not null)
                {
                    var handleLocal = NewLocal(FieldHandleType);
                    EmitSlotPhiValue(ctx, val, FieldHandleType);
                    ctx.IL.Add(CilOpCodes.Stloc, handleLocal); NotePhiStore(handleLocal);
                    RecordLocalProvenance(handleLocal, val);
                    entryMap[k] = handleLocal;
                    _slots[k] = new LocalExpr(handleLocal);
                    _slotLocals[k] = handleLocal;
                    _slotArgs.Remove(k);
                    _slotProvenance[k] = GetLocalProvenance(handleLocal);
                    continue;
                }
                if (HasNativeOrUnstorable(val))
                    continue;
                var scalar = val.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8;
                var reference = val.Kind == ValueKind.Ref || val is StringExpr;
                if (!scalar && !reference) continue;
                if (ChooseSlotPhiType([val]) is not { } phiType) continue;
                var phiLocal = NewLocal(phiType);
                EmitSlotPhiValue(ctx, val, phiType);
                ctx.IL.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
                RecordLocalProvenance(phiLocal, val);
                entryMap[k] = phiLocal;
                _slots[k] = new LocalExpr(phiLocal);
                _slotLocals[k] = phiLocal;
                _slotArgs.Remove(k);
                _slotProvenance[k] = GetLocalProvenance(phiLocal);
            }
            return;
        }
        foreach (var (k, phiLocal) in entryMap)
        {
            if (!_slots.TryGetValue(k, out var val)
                || HasNativeOrUnstorable(val) && FieldHandleToken(val) is null) continue;
            if (val is LocalExpr le && le.Local == phiLocal) continue;
            if (FieldHandleToken(val) is null
                && ChooseSlotPhiType([new LocalExpr(phiLocal), val]) is null) continue;
            EmitSlotPhiValue(ctx, val, phiLocal.VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
            RecordLocalProvenance(phiLocal, val);
        }
    }

    private void SaveSlots(EmitContext ctx, NativeBlock block, IReadOnlyDictionary<CilLocalVariable, CilLocalVariable>? snapshots = null)
    {
        if (AllowDeferredJoins && _inlinedBlocks.Contains(block))
            MergeInlinedEntrySlotExit(block);
        if (_exitSlotRecords.ContainsKey(block)) return;

        foreach (var s in block.Successors)
        {
            if (!_entrySlotLocals.TryGetValue(s, out var entryMap)) continue;
            foreach (var (k, phiLocal) in entryMap)
            {
                if (!_slots.TryGetValue(k, out var val)
                    || HasNativeOrUnstorable(val) && FieldHandleToken(val) is null) continue;
                if (val is LocalExpr le && le.Local == phiLocal) continue;
                if (FieldHandleToken(val) is null
                    && ChooseSlotPhiType([new LocalExpr(phiLocal), val]) is null) continue;
                EmitSlotPhiValue(ctx, snapshots is null ? val : SubstituteLocal(val, snapshots), phiLocal.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
                RecordLocalProvenance(phiLocal, val);
                _slots[k] = new LocalExpr(phiLocal);
                _slotLocals[k] = phiLocal;
                _slotProvenance[k] = GetLocalProvenance(phiLocal);
                _slotArgs.Remove(k);
            }
        }

        var minKey = -RspDelta;
        var snapSlots = _slots.Where(kv => IsLiveSlotKey(kv.Key, minKey)).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapWidths = _slotWidths.Where(kv => IsLiveSlotKey(kv.Key, minKey)).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapLocals = _slotLocals.Where(kv => IsLiveSlotKey(kv.Key, minKey)).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapArgs = _slotArgs.Where(kv => IsLiveSlotKey(kv.Key, minKey)).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapProvenance = _slotProvenance.Where(kv => IsLiveSlotKey(kv.Key, minKey)).ToDictionary(kv => kv.Key, kv => kv.Value);
        _exitSlotRecords[block] = new SlotExitRecord(snapSlots, snapWidths, snapLocals, snapArgs, snapProvenance, ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null);
    }

    private void MaterializePendingJoinPredecessors(List<NativeBlock> preds, Register r)
    {
        foreach (var pred in preds)
        {
            if (!_pendingNewObjExits.TryGetValue((pred, r), out var pe) || pe.Pending.IsMaterialized) continue;
            var local = SpillLocalFor(r, pe.Pending.Type);
            MaterializePendingNewObjExit(pred, r, local);
        }
    }

    private void MaterializePendingNewObjExit(NativeBlock pred, Register r, CilLocalVariable target)
    {
        if (!_pendingNewObjExits.TryGetValue((pred, r), out var pe)) return;
        if (_pendingNewObjParents.Remove(pe.Pending, out var parents))
        {
            foreach (var (gp, gr) in parents)
                MaterializePendingNewObjExit(gp, gr, target);
            var localExpr = new LocalExpr(target);
            if (_exit.TryGetValue(pred, out var exitMap)) exitMap[r] = localExpr;
            if (!_exitSpills.TryGetValue(pred, out var blockSpills))
                _exitSpills[pred] = blockSpills = [];
            if (!blockSpills.TryGetValue(r, out var recList))
                blockSpills[r] = recList = [];
            recList.Add(new SpillRecord(target, null, pe.Anchor, localExpr, pe.Ctx.IL));
            _pendingNewObjExits.Remove((pred, r));
            return;
        }
        var tempBody = new CilMethodBody();
        var tempCtx = pe.Ctx.CloneFor(tempBody.Instructions);
        var mat = pe.Pending.MaterializeInto(tempCtx, target);
        if (tempBody.Instructions.Count > 0)
            InsertAfter(pe.Ctx.IL, pe.Anchor, [.. tempBody.Instructions]);
        var stloc = tempBody.Instructions.Count > 0 ? tempBody.Instructions[^1] : null;
        if (_exit.TryGetValue(pred, out var predExit)) predExit[r] = mat;
        if (!_exitSpills.TryGetValue(pred, out var spills))
            _exitSpills[pred] = spills = [];
        if (!spills.TryGetValue(r, out var recs))
            spills[r] = recs = [];
        recs.Add(new SpillRecord(mat.Local, stloc, pe.Anchor, pe.Pending, pe.Ctx.IL));
        _pendingNewObjExits.Remove((pred, r));
    }

    /// <summary>
    /// Deferred slot phi for a join reached before every predecessor is lifted (a loop
    /// header whose back edge is still pending). Copying the sole lifted predecessor's
    /// slot value into the header asserts that value on every iteration: an accumulator
    /// kept in a stack slot (`mov ecx,[slot]; add ecx,…; mov [slot],ecx`) then reads as
    /// its initial constant in the body and at the loop exit, silently dropping every
    /// update. Minting a phi local instead, splicing the lifted predecessors' stores
    /// into it, and registering it in the entry map lets each later predecessor store
    /// its own value on arrival (see <see cref="SaveSlots"/>), exactly like a register
    /// deferred join. Declines for shapes a phi local cannot faithfully carry
    /// (markers, packed lanes, struct chunks, native residue, mixed kinds).
    /// </summary>
    private bool TryDeferredSlotPhi(NativeBlock block, long k, List<Expr> vals, List<SlotExitRecord> records)
    {
        if (vals.Count == 0)
            return false;
        // Differing field tokens stored to one slot join exactly as
        // they do in a register: each arm materializes its token as
        // ldtoken into one RuntimeFieldHandle phi local, and later
        // predecessors store into it through the entry map. An
        // unresolvable marker declines and keeps the honest residue.
        if (vals.All(IsFieldHandleValue))
        {
            var handleLocal = NewLocal(FieldHandleType);
            (_entrySlotLocals.TryGetValue(block, out var handleEm) ? handleEm : _entrySlotLocals[block] = [])[k] = handleLocal;
            foreach (var rec in records)
            {
                var val = rec.Slots[k];
                if (val is LocalExpr le && le.Local == handleLocal) continue;
                SpliceSlotPhiStore(rec, val, handleLocal);
            }
            _slots[k] = new LocalExpr(handleLocal);
            _slotLocals[k] = handleLocal;
            _slotArgs.Remove(k);
            RecordPhiProvenance(handleLocal, vals);
            _slotProvenance[k] = GetLocalProvenance(handleLocal);
            return true;
        }
        if (vals.Any(HasNativeOrUnstorable))
            return false;
        if (vals.All(v => v is LocalExpr le && le.Local == ((LocalExpr)vals[0]).Local))
            return false; // already one local; the entry map carries later stores into it
        var scalar = vals.All(v => v.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
            && vals.Select(v => v.Kind).Distinct().Count() == 1;
        var reference = vals.All(v => v.Kind == ValueKind.Ref || v is ConstExpr { Value: 0 } or StringExpr)
            && vals.Any(v => v.Kind == ValueKind.Ref || v is StringExpr);
        if (!scalar && !reference) return false;
        if (ChooseSlotPhiType(vals) is not { } phiType) return false;
        var phiLocal = NewLocal(phiType);
        (_entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [])[k] = phiLocal;
        foreach (var rec in records)
        {
            var val = rec.Slots[k];
            if (val is LocalExpr le && le.Local == phiLocal) continue;
            SpliceSlotPhiStore(rec, val, phiLocal);
        }
        _slots[k] = new LocalExpr(phiLocal);
        _slotLocals[k] = phiLocal;
        _slotArgs.Remove(k);
        RecordPhiProvenance(phiLocal, vals);
        _slotProvenance[k] = GetLocalProvenance(phiLocal);
        return true;
    }

    private void RestoreSlots(NativeBlock block, List<NativeBlock> preds, bool allDone)
    {
        // Slots at or above the entry RSP are this function's home area: the shadow space of the incoming arguments
        // and the `this` a prologue spills there. A frame adjustment never moves them, so the argument a read returns
        // is the same on every path — including blocks the CFG reaches without a listed predecessor (jump-table
        // targets, shared epilogues). Ordinary values and locals are not kept: the home area doubles as scratch space
        // (`mov [rsp+18h],eax` spills a temporary into it), so carrying those across a join would resurrect a dead
        // store, and a stale temporary changes the shape of the lifted body. Frame-local slots below the entry RSP
        // stay path dependent and are rebuilt from the predecessor records.
        var homeSlots = _slots.Where(kv => kv.Key >= 0 && kv.Value is ArgExpr).ToDictionary(kv => kv.Key, kv => kv.Value);
        var homeArgs = _slotArgs.Where(kv => kv.Key >= 0).ToDictionary(kv => kv.Key, kv => kv.Value);
        _slots.Clear();
        _slotWidths.Clear();
        _slotLocals.Clear();
        _slotArgs.Clear();
        _slotProvenance.Clear();
        void KeepHomeSlots()
        {
            if (!KeepHomeSlotsEnabled) return;
            foreach (var (k, v) in homeSlots) _slots.TryAdd(k, v);
            foreach (var (k, v) in homeArgs) _slotArgs.TryAdd(k, v);
            // Home-slot provenance: a descriptor marker written to a home slot on
            // every recorded path (agreeing identity, never poisoned by a
            // disagreeing write) is restored even when this block has no
            // predecessor record for the slot. Disagreement declined at merge
            // time and restores nothing.
            foreach (var (k, provenance) in _homeSlotProvenance)
                if (ExcludedDeferredJoins?.Contains(new(block.Va, Register.None, k)) != true
                    && provenance.Marker is { } marker && _slots.TryAdd(k, marker))
                    _slotProvenance[k] = provenance;
        }

        var records = preds
            .Where(_exitSlotRecords.ContainsKey)
            .Select(p => _exitSlotRecords[p])
            .ToList();
        if (records.Count == 0)
        {
            KeepHomeSlots();
            return;
        }

        if (records.Count == 1)
        {
            var rec = records[0];
            foreach (var (k, v) in rec.Slots)
                if (allDone || v is not MarkerExpr || TryDeferEntrySlot(block, k, v, records.Count)) _slots[k] = v;
            foreach (var (k, w) in rec.SlotWidths)
                if (_slots.TryGetValue(k, out var slotVal) && (allDone || w == 2 && TryDeferSlotWidth(block, k, w, slotVal)))
                    _slotWidths[k] = w;
            foreach (var (k, l) in rec.SlotLocals) _slotLocals[k] = l;
            foreach (var (k, a) in rec.SlotArgs) _slotArgs[k] = a;
            foreach (var (k, provenance) in rec.SlotProvenance)
                if (_slots.ContainsKey(k)) _slotProvenance[k] = provenance;

            if (!allDone)
            {
                var entryMap = _entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [];
                foreach (var k in rec.Slots.Keys.Where(k => IsLiveSlotKey(k, -RspDelta)))
                {
                    if (rec.Slots[k] is LocalExpr le)
                        entryMap[k] = le.Local;
                }
                // Unlifted predecessors (a pending back edge) may carry a different
                // value in this slot; a non-local lifted value needs a deferred phi
                // local or the header and loop exit read the initial value forever.
                if (preds.Count > records.Count)
                    foreach (var k in rec.Slots.Keys.Where(k => IsLiveSlotKey(k, -RspDelta)).ToList())
                        TryDeferredSlotPhi(block, k, [rec.Slots[k]], records);
            }
            KeepHomeSlots();
            return;
        }

        KeepHomeSlots();
        var minKey = -RspDelta;
        // Ceiling detail: frame slots present on some predecessors only cannot
        // join; count them by presence fraction and value kind.
        if (ShapeCounters.Enabled)
            foreach (var k in records.SelectMany(r => r.Slots.Keys).Distinct().Where(k => IsLiveSlotKey(k, minKey)))
            {
                var present = records.Count(r => r.Slots.ContainsKey(k));
                if (present < records.Count)
                    ShapeCounters.Hit(
                        $"slot-phi-missing:present{present}of{records.Count}:kind{records.First(r => r.Slots.ContainsKey(k)).Slots[k].Kind}"
                        + $":key{(k < 0 ? "neg" : k < 0x20 ? "shadow" : k < 0x100 ? "frame" : "high")}"
                        + $":preds{Math.Min(preds.Count, 8)}");
            }
        var commonKeys = records[0].Slots.Keys
            .Where(k => IsLiveSlotKey(k, minKey) && records.All(r => r.Slots.ContainsKey(k)))
            .ToList();

        foreach (var k in commonKeys)
        {
            var vals = records.Select(r => r.Slots[k]).ToList();
            var first = vals[0];
            if (preds.Count > records.Count && TryDeferredSlotPhi(block, k, vals, records))
                continue;
            if (vals.All(v => SameValue(v, first)))
            {
                if (!allDone && first is MarkerExpr && !TryDeferEntrySlot(block, k, first, records.Count)) continue;
                _slots[k] = first;
                if (allDone && records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                    && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var commonWidth])
                    _slotWidths[k] = commonWidth;
                if (records.All(r => r.SlotLocals.ContainsKey(k))
                    && records.Select(r => r.SlotLocals[k]).Distinct().ToList() is [var commonLocal])
                    _slotLocals[k] = commonLocal;
                if (records.All(r => r.SlotArgs.ContainsKey(k))
                    && records.Select(r => r.SlotArgs[k]).Distinct().ToList() is [var commonArg])
                    _slotArgs[k] = commonArg;
                if (!allDone && first is LocalExpr le)
                    (_entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [])[k] = le.Local;
                _slotProvenance[k] = records
                    .Select(r => r.SlotProvenance.GetValueOrDefault(k, ValueProvenance.Of(r.Slots[k], this)))
                    .Aggregate(ValueProvenance.Merge);
                continue;
            }

            // Differing expressions with agreeing marker provenance (same descriptor
            // identity on every predecessor) restore the marker; disagreeing
            // provenance declines below to residue.
            var mergedProvenance = records
                .Select(r => r.SlotProvenance.GetValueOrDefault(k, ValueProvenance.Of(r.Slots[k], this)))
                .Aggregate(ValueProvenance.Merge);
            if (allDone && mergedProvenance.Marker is { } slotMarker)
            {
                _slots[k] = slotMarker;
                _slotProvenance[k] = mergedProvenance;
                continue;
            }

            // Differing field tokens in one slot: the slot form of the
            // merged-handle register join above. Every arm must prove
            // its token (or already be a handle local); anything else
            // declines below exactly as before.
            if (vals.All(IsFieldHandleValue))
            {
                var handleLocal = NewLocal(FieldHandleType);
                (_entrySlotLocals.TryGetValue(block, out var handleEm) ? handleEm : _entrySlotLocals[block] = [])[k] = handleLocal;
                foreach (var rec in records)
                {
                    var val = rec.Slots[k];
                    if (val is LocalExpr le && le.Local == handleLocal) continue;
                    SpliceSlotPhiStore(rec, val, handleLocal);
                }
                _slots[k] = new LocalExpr(handleLocal);
                _slotLocals[k] = handleLocal;
                _slotArgs.Remove(k);
                RecordPhiProvenance(handleLocal, vals);
                _slotProvenance[k] = GetLocalProvenance(handleLocal);
                if (records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                    && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var handleWidth])
                    _slotWidths[k] = handleWidth;
                continue;
            }

            // On x64, restrict differing stack values to scalar slots (and, outside iterator
            // bodies, reference slots of one type, possibly mixed with a null constant on
            // some predecessor) with all incoming states present.
            var scalarUniform = first.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
                && vals.All(v => v.Kind == first.Kind);
            var refNonNull = vals.Where(v => v is not ConstExpr).Select(v => v.Type).OfType<TypeSignature>().Distinct(SignatureComparer.Default).Count();
            var hasNullRefType = vals.Any(v => v is not ConstExpr && v.Type is null);
            // Differing reference types do not join into an object phi local:
            // downstream typed uses then decline
            // and residue grows. Their per-arm types stay in provenance union
            // for consumers that can answer for every arm.
            var refUniform = KeepHomeSlotsEnabled
                && vals.Any(v => v.Kind == ValueKind.Ref)
                && vals.All(v => v.Kind == ValueKind.Ref || v is ConstExpr { Value: 0 })
                && refNonNull + (hasNullRefType ? 1 : 0) <= 1;
            // Differing scalar kinds in one slot (int bits on one arm, double
            // bits on another) join as an integer bits local of the slot
            // width: every arm's bits are exact, and a later typed read
            // reinterprets the same bits. Reference arms never join this way.
            var scalarBitsWidth = records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var bitsWidth]
                && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
                && (bitsWidth == 8 || bitsWidth == 4 && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.R4))
                ? bitsWidth : 0;
            if (ArgumentLocations.Abi != NativeAbi.Win32
                && (!allDone || !(scalarUniform || refUniform || scalarBitsWidth > 0)))
            {
                ShapeCounters.Hit(
                    $"slot-phi-decline:{(!allDone ? "not-all-done" : "kind-mix")}"
                    + $":kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}"
                    + $":types{vals.Select(v => v.Type?.FullName).Where(t => t is not null).Distinct().Count()}");
                continue;
            }

            // Packed arms splice lane by lane, so the lanes themselves must be
            // clean; a native lane would materialize as Asm on that predecessor.
            if (vals.All(v => v is PackedFloatsExpr pf
                    && !HasNativeOrUnstorable(pf.Lane0) && !HasNativeOrUnstorable(pf.Lane1)))
            {
                var pairs = vals.Cast<PackedFloatsExpr>().ToList();
                var single = pairs[0].Type ?? corlib.Single;
                var lo = NewLocal(single);
                var hi = NewLocal(single);
                foreach (var rec in records)
                {
                    var pf = (PackedFloatsExpr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pf.Lane0, lo);
                    SpliceSlotPhiStore(rec, pf.Lane1, hi);
                }
                _slots[k] = new PackedFloatsExpr(new LocalExpr(lo), new LocalExpr(hi), single);
                continue;
            }

            if (vals.All(v => v is PackedFloat4Expr pf4
                    && !HasNativeOrUnstorable(pf4.Lane0) && !HasNativeOrUnstorable(pf4.Lane1)
                    && !HasNativeOrUnstorable(pf4.Lane2) && !HasNativeOrUnstorable(pf4.Lane3)))
            {
                var quads = vals.Cast<PackedFloat4Expr>().ToList();
                var single = quads[0].Type ?? corlib.Single;
                var l0 = NewLocal(single);
                var l1 = NewLocal(single);
                var l2 = NewLocal(single);
                var l3 = NewLocal(single);
                foreach (var rec in records)
                {
                    var pf4 = (PackedFloat4Expr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pf4.Lane0, l0);
                    SpliceSlotPhiStore(rec, pf4.Lane1, l1);
                    SpliceSlotPhiStore(rec, pf4.Lane2, l2);
                    SpliceSlotPhiStore(rec, pf4.Lane3, l3);
                }
                _slots[k] = new PackedFloat4Expr(new LocalExpr(l0), new LocalExpr(l1), new LocalExpr(l2), new LocalExpr(l3), single);
                continue;
            }

            if (vals.All(v => v is PackedIntsExpr pi
                    && !HasNativeOrUnstorable(pi.Lo) && !HasNativeOrUnstorable(pi.Hi)))
            {
                var pairs = vals.Cast<PackedIntsExpr>().ToList();
                var lo = NewLocal(corlib.Int32);
                var hi = NewLocal(corlib.Int32);
                foreach (var rec in records)
                {
                    var pi = (PackedIntsExpr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pi.Lo, lo);
                    SpliceSlotPhiStore(rec, pi.Hi, hi);
                }
                _slots[k] = new PackedIntsExpr(new LocalExpr(lo), new LocalExpr(hi));
                continue;
            }

            // Same gate as the deferred phi: when TryDeferredSlotPhi declined
            // a wrapped native value (or this is the Win32 multi-record path,
            // which reaches here with predecessors still unlifted), forming
            // the phi here would splice that residue into every predecessor.
            if (vals.Any(HasNativeOrUnstorable))
                ShapeCounters.Hit(
                    $"slot-phi-decline:not-storable:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}"
                    + $":native{(vals.Any(HasNativeOrUnstorable) ? "yes" : "no")}");
            if (!vals.Any(HasNativeOrUnstorable))
            {
                var phiType = scalarBitsWidth > 0 && !scalarUniform
                    ? scalarBitsWidth == 8 ? corlib.Int64 : corlib.Int32
                    : ChooseSlotPhiType(vals);
                if (scalarBitsWidth > 0 && !scalarUniform && phiType is not null)
                    ShapeCounters.Hit($"slot-phi-scalar-bits:width{scalarBitsWidth}:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}");
                if (phiType is null)
                {
                    ShapeCounters.Hit(
                        $"slot-phi-decline:no-phi-type:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}");
                    continue;
                }
                var phiLocal = NewLocal(phiType);
                (_entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [])[k] = phiLocal;
                foreach (var rec in records)
                {
                    var val = rec.Slots[k];
                    if (val is LocalExpr le && le.Local == phiLocal) continue;
                    SpliceSlotPhiStore(rec, val, phiLocal);
                }
                _slots[k] = new LocalExpr(phiLocal);
                _slotLocals[k] = phiLocal;
                RecordPhiProvenance(phiLocal, vals);
                _slotProvenance[k] = GetLocalProvenance(phiLocal);
                if (records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                    && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var phiWidth])
                    _slotWidths[k] = phiWidth;
            }
        }
    }

    private TypeSignature? ChooseSlotPhiType(IReadOnlyList<Expr> vals) =>
        JoinPhiHelpers.ChooseSlotPhiType(vals, corlib, Mem);

    private List<CilInstruction> SpliceSlotPhiStore(SlotExitRecord rec, Expr val, CilLocalVariable phiLocal)
    {
        var tempBody = new CilMethodBody();
        var tempCtx = rec.Ctx.CloneFor(tempBody.Instructions);
        EmitSlotPhiValue(tempCtx, val, phiLocal.VariableType);
        tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
        var instrs = tempBody.Instructions.ToArray();
        InsertAfter(rec.Ctx.IL, rec.Anchor, instrs);
        if (instrs.Length > 0) rec.Anchor = instrs[^1];
        return [.. instrs];
    }

    /// <summary>
    /// Phi-copy struct-slot binding at a join: when every bound predecessor
    /// agrees on the slot's type and size but the binding itself did not
    /// survive the merge (a fresh copy local per arm, or a binding on only
    /// some arms), bind the slot to one phi local and splice a copy of each
    /// arm's proven slot contents into it at that arm's exit. An unbound arm
    /// must prove its contents from its exit record: a whole struct value
    /// of the same type in the slot, a whole-width chunk of one, or an exact
    /// zero store covering the slot. Anything else declines and the slot
    /// stays unbound, exactly as before. Restricted to the Win64 ABI outside
    /// iterator bodies, with every predecessor lifted and entry-reachable,
    /// and no live address of an arm's bound local (a write through that
    /// address after the join would miss the phi copy; a slot-relative
    /// address placeholder is fine, it resolves against the phi binding).
    /// </summary>
    private void TryPhiCopyStructSlots(NativeBlock block)
    {
        if (Slots is null || Slots.PendingPhiCandidates.Count == 0
            || EnvSwitches.IsOn(EnvSwitches.NoStructPhiCopy)) return;
        foreach (var cand in Slots.PendingPhiCandidates)
        {
            var boundCount = cand.Arms.Count(a => a.Local is not null);
            string? decline = null;
            var sources = new List<(NativeBlock Pred, Expr? Source, bool Zero,
                IReadOnlyList<(AsmResolver.DotNet.IFieldDescriptor Field, TypeSignature FieldType, Expr Value)>? Lanes)>();
            if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.Win32)) decline = "abi";
            else if (!KeepHomeSlotsEnabled) decline = "iterator";
            else if (Expr.KindOf(cand.Type) != ValueKind.Struct || cand.Size <= 0) decline = "kind";
            else if (cand.Arms.Count != block.Predecessors.Count) decline = "unlifted-pred";
            else if (block.Predecessors.Any(p => !p.IsEntryReachable)) decline = "unreachable-pred";
            else if (cand.Arms.Any(a => _inlinedBlocks.Contains(a.Pred))) decline = "inlined-pred";
            else if (cand.Arms.Any(a => !_exitSlotRecords.ContainsKey(a.Pred))) decline = "no-exit-record";
            else if (Slots.Overlaps(cand.Key, cand.Size)) decline = "overlap-bound";
            else if (LiveAddressOfAny(cand.Arms.Select(a => a.Local).OfType<CilLocalVariable>().ToHashSet()))
                decline = "live-address";
            else
            {
                foreach (var (pred, local, touched) in cand.Arms)
                {
                    if (local is not null)
                    {
                        sources.Add((pred, new LocalExpr(local), false, null));
                        continue;
                    }
                    if (!_exitSlotRecords.TryGetValue(pred, out var rec))
                    {
                        decline = "no-exit-record";
                        break;
                    }
                    var val = rec.Slots.GetValueOrDefault(cand.Key);
                    switch (val)
                    {
                        case StructChunkExpr { Offset: 0 } chunk
                            when chunk.Size >= cand.Size && chunk.Source.Type is { } chunkType
                                && SignatureComparer.Default.Equals(chunkType, cand.Type)
                                && IsStorable(chunk.Source) && chunk.Source is not NativeExpr:
                            sources.Add((pred, chunk.Source, false, null));
                            break;
                        case ConstExpr { Value: 0 }
                            when rec.SlotWidths.GetValueOrDefault(cand.Key) >= cand.Size:
                            sources.Add((pred, null, true, null));
                            break;
                        case { Kind: ValueKind.Struct } whole
                            when whole.Type is { } wholeType
                                && SignatureComparer.Default.Equals(wholeType, cand.Type)
                                && IsStorable(whole) && whole is not NativeExpr:
                            sources.Add((pred, whole, false, null));
                            break;
                        default:
                            // Piecewise contents: every field lane proven
                            // in the arm's exit record composes the phi.
                            if (TryPiecewiseLanes(rec, cand.Key, cand.Size, cand.Type) is { } lanes)
                            {
                                sources.Add((pred, null, false, lanes));
                                break;
                            }
                            decline = val is null
                                ? rec.Slots.Keys.Any(k => k > cand.Key && k < cand.Key + cand.Size)
                                    ? "unbound-piecewise" : "unbound-absent"
                                : $"unbound-{val.GetType().Name}/{val.Kind}";
                            if (val is null && ShapeCounters.Enabled)
                            {
                                var near = rec.Slots.Keys.Count(k =>
                                    k >= cand.Key - 16 && k < cand.Key + cand.Size + 16);
                                var slotLocal = rec.SlotLocals.GetValueOrDefault(cand.Key);
                                ShapeCounters.Hit(
                                    $"struct-slot-phi-absent:touched{(touched ? "yes" : "no")}"
                                    + $":near{Math.Min(near, 8)}"
                                    + $":slotlocal{(slotLocal is null ? "none" : SignatureComparer.Default.Equals(slotLocal.VariableType, cand.Type) ? "type-eq" : "other")}"
                                    + $":size{cand.Size}");
                            }
                            break;
                    }
                    if (decline is not null) break;
                }
            }
            ShapeCounters.Hit(
                $"struct-slot-phi:preds{Math.Min(block.Predecessors.Count, 8)}"
                + $":bound{boundCount}:size{cand.Size}"
                + $":mutable{(cand.AnyMutable ? "yes" : "no")}"
                + $":{(decline is null ? "applied" : $"decline-{decline}")}");
            if (decline is not null) continue;

            var phi = NewLocal(cand.Type);
            foreach (var (pred, source, zero, lanes) in sources)
            {
                var rec = _exitSlotRecords[pred];
                SpliceStructPhiArm(rec, phi, cand.Type, source, zero, lanes);
                NotePhiStore(phi);
            }
            // The phi local is the slot's place now: drop any merged value
            // entries inside it so no stale arm value can be read directly.
            for (var k = cand.Key; k < cand.Key + cand.Size; k++)
                if (_slots.ContainsKey(k) || _slotWidths.ContainsKey(k))
                    ClearSlot(k, "phi-copy");
            Slots.BindPhi(cand.Key, phi, cand.Size, cand.AnyMutable);
            SetSlotLocal(cand.Key, phi);
        }
    }

    private void SpliceStructPhiArm(
        SlotExitRecord rec,
        CilLocalVariable phi,
        TypeSignature type,
        Expr? source,
        bool zero,
        IReadOnlyList<(AsmResolver.DotNet.IFieldDescriptor Field, TypeSignature FieldType, Expr Value)>? lanes)
    {
        if (zero || lanes is not null)
        {
            var tempBody = new CilMethodBody();
            var tempCtx = rec.Ctx.CloneFor(tempBody.Instructions);
            tempBody.Instructions.Add(CilOpCodes.Ldloca, phi);
            tempBody.Instructions.Add(CilOpCodes.Initobj, Expr.TypeToken(type));
            if (lanes is not null)
            {
                foreach (var (field, fieldType, laneValue) in lanes)
                {
                    tempBody.Instructions.Add(CilOpCodes.Ldloca, phi);
                    Expr.EmitAs(tempCtx, laneValue, fieldType);
                    tempBody.Instructions.Add(CilOpCodes.Stfld, field);
                }
            }
            var instrs = tempBody.Instructions.ToArray();
            InsertAfter(rec.Ctx.IL, rec.Anchor, instrs);
            if (instrs.Length > 0) rec.Anchor = instrs[^1];
        }
        else SplicePhiCopy(rec, source!, phi);
    }

    /// <summary>
    /// Joins differing struct-typed addresses (<see cref="AddressExpr"/> or <see cref="StackAddrPlaceholder"/>)
    /// across lifted predecessors into a single shared struct phi local by splicing a value copy at each
    /// predecessor exit. Declines unless every predecessor resolves to the exact same value-type signature
    /// with a storable whole value, zero init, or complete piecewise float lanes.
    /// </summary>
    private bool TryJoinStructAddresses(
        List<NativeBlock> preds,
        List<Expr?> values,
        out AddressExpr joined)
    {
        joined = null!;
        if (Mem is null || !KeepHomeSlotsEnabled || ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.Win32))
            return false;
        if (preds.Count < 2 || values.Count != preds.Count) return false;
        if (preds.Any(p => !p.IsEntryReachable || _inlinedBlocks.Contains(p) || !_exitSlotRecords.ContainsKey(p)))
            return false;

        TypeSignature? commonType = null;
        bool AgreeType(TypeSignature? candidate)
        {
            if (candidate is null || Expr.KindOf(candidate) != ValueKind.Struct || Mem.ValueSize(candidate) <= 0)
                return false;
            if (commonType is null) { commonType = candidate; return true; }
            return SignatureComparer.Default.Equals(commonType, candidate);
        }

        // Pass 1: discover the unique common struct type across predecessors.
        for (var i = 0; i < preds.Count; i++)
        {
            var p = preds[i];
            var v = values[i];
            if (v is AddressExpr addr)
            {
                if (!AgreeType(addr.Target.Type)) return false;
            }
            else if (v is StackAddrPlaceholder sp)
            {
                if (Slots is not null && Slots.TryGetExitLocal(p, sp.Key, out var exitLocal, out _))
                {
                    if (!AgreeType(exitLocal.VariableType)) return false;
                }
                else if (_exitSlotRecords[p].Slots.GetValueOrDefault(sp.Key) is { } slotVal)
                {
                    var slotType = slotVal switch
                    {
                        StructChunkExpr { Offset: 0 } chunk => chunk.Source.Type,
                        { Kind: ValueKind.Struct } whole => whole.Type,
                        _ => null,
                    };
                    if (slotType is not null && !AgreeType(slotType)) return false;
                }
            }
            else return false;
        }
        if (commonType is null) return false;
        var size = Mem.ValueSize(commonType);
        if (size <= 0) return false;

        // Pass 2: prove every arm's source value (whole struct, zero, or complete piecewise lanes).
        var arms = new List<(NativeBlock Pred, Expr? Source, bool Zero,
            IReadOnlyList<(AsmResolver.DotNet.IFieldDescriptor Field, TypeSignature FieldType, Expr Value)>? Lanes)>(preds.Count);
        for (var i = 0; i < preds.Count; i++)
        {
            var p = preds[i];
            var rec = _exitSlotRecords[p];
            var v = values[i];
            if (v is AddressExpr addr)
            {
                var target = addr.Target;
                if (!IsStorable(target) || target is NativeExpr || HasNativeOrUnstorable(target))
                    return false;
                arms.Add((p, target, false, null));
            }
            else if (v is StackAddrPlaceholder sp)
            {
                if (Slots is not null && Slots.TryGetExitLocal(p, sp.Key, out var exitLocal, out var exitSize)
                    && exitSize == size && SignatureComparer.Default.Equals(exitLocal.VariableType, commonType))
                {
                    arms.Add((p, new LocalExpr(exitLocal), false, null));
                    continue;
                }
                var slotVal = rec.Slots.GetValueOrDefault(sp.Key);
                switch (slotVal)
                {
                    case StructChunkExpr { Offset: 0 } chunk
                        when chunk.Size >= size && chunk.Source.Type is { } chunkType
                            && SignatureComparer.Default.Equals(chunkType, commonType)
                            && IsStorable(chunk.Source) && chunk.Source is not NativeExpr:
                        arms.Add((p, chunk.Source, false, null));
                        break;
                    case ConstExpr { Value: 0 }
                        when rec.SlotWidths.GetValueOrDefault(sp.Key) >= size:
                        arms.Add((p, null, true, null));
                        break;
                    case { Kind: ValueKind.Struct } whole
                        when whole.Type is { } wholeType
                            && SignatureComparer.Default.Equals(wholeType, commonType)
                            && IsStorable(whole) && whole is not NativeExpr:
                        arms.Add((p, whole, false, null));
                        break;
                    default:
                        if (TryPiecewiseLanes(rec, sp.Key, size, commonType) is { } lanes)
                            arms.Add((p, null, false, lanes));
                        else
                            return false;
                        break;
                }
            }
            else return false;
        }

        var phi = NewLocal(commonType);
        foreach (var (pred, source, zero, lanes) in arms)
        {
            var rec = _exitSlotRecords[pred];
            SpliceStructPhiArm(rec, phi, commonType, source, zero, lanes);
            NotePhiStore(phi);
        }
        ShapeCounters.Hit($"struct-addr-phi:preds{Math.Min(preds.Count, 8)}:size{size}:applied");
        joined = new AddressExpr(new LocalExpr(phi));
        return true;
    }

    // Every instance field of the slot type proven as a clean lane value
    // at its exact offset in the arm's exit record. A missing, wide,
    // chunk or residue lane declines the whole composition.
    private IReadOnlyList<(AsmResolver.DotNet.IFieldDescriptor Field, TypeSignature FieldType, Expr Value)>? TryPiecewiseLanes(
        SlotExitRecord rec, long key, int size, TypeSignature type)
    {
        if (Mem is null) return null;
        var td = Mem.TypeDefOf(type);
        if (td < 0) return null;
        var fields = Mem.FieldsOf(td, type).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return null;
        // Packed SIMD slot holding all 4 float lanes (e.g. Color / Vector4 / Quaternion).
        if (size == 16 && fields.Count == 4
            && rec.Slots.GetValueOrDefault(key) is PackedFloat4Expr pf4)
        {
            var packedLanes = new List<(AsmResolver.DotNet.IFieldDescriptor, TypeSignature, Expr)>(4);
            var ok = true;
            for (var idx = 0; idx < 4; idx++)
            {
                var f = fields[idx];
                var ft = Mem.FieldType(f, type);
                if (f.Offset != idx * 4 || Mem.ValueSize(ft) != 4 || Expr.KindOf(ft) != ValueKind.R4
                    || Mem.FieldRef(f, type) is not { } member)
                { ok = false; break; }
                var lane = idx switch { 0 => pf4.Lane0, 1 => pf4.Lane1, 2 => pf4.Lane2, _ => pf4.Lane3 };
                if (lane is NativeExpr or MarkerExpr or AddressExpr or StackAddrPlaceholder || !IsStorable(lane))
                { ok = false; break; }
                packedLanes.Add((member, ft, lane));
            }
            if (ok) return packedLanes;
        }
        var lanes = new List<(AsmResolver.DotNet.IFieldDescriptor, TypeSignature, Expr)>();
        foreach (var f in fields)
        {
            var fieldType = Mem.FieldType(f, type);
            var fieldSize = Mem.ValueSize(fieldType);
            if (fieldSize <= 0 || f.Offset < 0 || f.Offset + fieldSize > size) return null;
            var val = rec.Slots.GetValueOrDefault(key + f.Offset);
            var width = rec.SlotWidths.GetValueOrDefault(key + f.Offset);
            // Extract scalar float lane from a 2-lane PackedFloatsExpr stored at an adjacent offset.
            if (val is null && f.Offset >= 4 && fieldSize == 4 && Expr.KindOf(fieldType) == ValueKind.R4
                && rec.Slots.GetValueOrDefault(key + f.Offset - 4) is PackedFloatsExpr prevPair)
            {
                val = prevPair.Lane1;
                width = 4;
            }
            else if (val is PackedFloatsExpr pair && fieldSize == 4 && Expr.KindOf(fieldType) == ValueKind.R4)
            {
                val = pair.Lane0;
                width = 4;
            }
            if (val is null || val is NativeExpr or MarkerExpr or AddressExpr
                    or StackAddrPlaceholder or StructChunkExpr
                || !IsStorable(val) || width > fieldSize)
                return null;
            var kindOk = val.Kind == Expr.KindOf(fieldType)
                || val is ConstExpr { Value: 0 };
            var typeOk = val.Type is null || val is ConstExpr
                || SignatureComparer.Default.Equals(val.Type, fieldType)
                || Expr.KindOf(fieldType) is ValueKind.I4 or ValueKind.I8
                    or ValueKind.R4 or ValueKind.R8;
            if (!kindOk || !typeOk) return null;
            if (Mem.FieldRef(f, type) is not { } member) return null;
            lanes.Add((member, fieldType, val));
        }
        return lanes.Count > 0 ? lanes : null;
    }

    private CilInstruction[] SplicePhiCopy(SlotExitRecord rec, Expr source, CilLocalVariable phi)
    {
        var tempBody = new CilMethodBody();
        var tempCtx = rec.Ctx.CloneFor(tempBody.Instructions);
        EmitSlotPhiValue(tempCtx, source, phi.VariableType);
        tempBody.Instructions.Add(CilOpCodes.Stloc, phi);
        var instrs = tempBody.Instructions.ToArray();
        InsertAfter(rec.Ctx.IL, rec.Anchor, instrs);
        if (instrs.Length > 0) rec.Anchor = instrs[^1];
        return instrs;
    }

    // A live address of an arm's bound local would let a post-join write
    // mutate that arm's copy instead of the phi place. Only shallow forms
    // are checked: an address value travels as itself or inside address
    // arithmetic, never nested inside a larger value expression.
    private bool LiveAddressOfAny(HashSet<CilLocalVariable> locals)
    {
        if (locals.Count == 0) return false;
        bool Hits(Expr? e, int depth) => depth > 4 ? false : e switch
        {
            AddressExpr { Target: LocalExpr target } => locals.Contains(target.Local),
            BinaryExpr b => Hits(b.Left, depth + 1) || Hits(b.Right, depth + 1),
            UnaryExpr u => Hits(u.Operand, depth + 1),
            ConvExpr c => Hits(c.Operand, depth + 1),
            _ => false,
        };
        return _regs.Values.Any(e => Hits(e, 0)) || _slots.Values.Any(e => Hits(e, 0));
    }

    private TypeSignature FieldHandleType =>
        corlib.CorLibScope.CreateTypeReference("System", "RuntimeFieldHandle").ToTypeSignature(true);

    /// <summary>The proven field token a value carries, or null: a
    /// field-info marker whose token the creating reader resolved, or
    /// one resolvable through the metadata here. Unresolvable markers
    /// decline everywhere a handle value is required.</summary>
    private AsmResolver.DotNet.IFieldDescriptor? FieldHandleToken(Expr val) => val switch
    {
        MarkerExpr { Marker: MarkerKind.FieldInfo, FieldToken: { } token } => token,
        MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { Kind: Registration.MetadataUsageKind.FieldInfo or Registration.MetadataUsageKind.FieldRva } usage } =>
            Mem?.ResolveFieldRefDescriptor(usage.Index),
        _ => null,
    };

    private bool IsFieldHandleValue(Expr val) =>
        FieldHandleToken(val) is not null
        || val is LocalExpr local && SignatureComparer.Default.Equals(local.Local.VariableType, FieldHandleType);

    private void EmitSlotPhiValue(EmitContext ctx, Expr val, TypeSignature targetType)
    {
        if (FieldHandleToken(val) is { } token
            && SignatureComparer.Default.Equals(targetType, FieldHandleType))
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, token);
            return;
        }
        JoinPhiHelpers.EmitPhiValue(ctx, val, targetType);
    }

}
