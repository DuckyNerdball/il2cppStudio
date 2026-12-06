using System.Globalization;
using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

/// <summary>
/// Recovers structured C# <c>try</c>/<c>catch</c>/<c>finally</c> regions from Clang 3.6 ARMv7
/// C++ EH landing pads (<c>__cxa_begin_catch</c>, <c>IsAssignableFrom</c>, <c>__cxa_end_catch</c>).
/// </summary>
internal static class Arm32EhRecovery
{
    public sealed record CatchClause(TypeSignature? ExceptionType, int EntryBlockIdx, int CaughtExSlotOffset);

    public sealed record EhPlan(
        int TryStartBlockIdx,
        int FinallyBlockIdx,
        int PostFinallyBlockIdx,
        long? ExitCodeSlotKey,
        long? ExitNormalValue,
        IReadOnlyList<CatchClause> Catches,
        HashSet<int> LandingPadBlocks,
        HashSet<int> CatchDispatchBlocks,
        HashSet<int> RethrowBlocks);

    public static EhPlan? TryAnalyze(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        HashSet<int> reachableFromEntry,
        Arm32HelperClassifier classifier,
        NativeSymbolizer sym,
        StubAssemblyBuilder stubs,
        AsmResolver.DotNet.ModuleDefinition module,
        IReadOnlyDictionary<uint, MetadataUsage> v16Usages,
        bool isThumb)
    {
        if (blocks.Count < 4) return null;

        var vaToBlock = new Dictionary<ulong, int>(blocks.Count);
        for (var i = 0; i < blocks.Count; i++) vaToBlock[blocks[i].Va] = i;

        var padBlocks = new List<int>();
        for (var i = 0; i < blocks.Count; i++)
        {
            if (reachableFromEntry.Contains(i)) continue;
            if (BlockCallsKind(insns, blocks[i].Start, blocks[i].End, classifier, Arm32HelperKind.CxaBeginCatch))
                padBlocks.Add(i);
        }
        if (padBlocks.Count == 0) return null;

        // Collect all catch-pad / unwind-pad chains and find candidate finally/continuation block.
        var landingPadBlocks = new HashSet<int>();
        var catchDispatchBlocks = new HashSet<int>();
        var catches = new List<CatchClause>();
        var finallyCandidates = new Dictionary<int, int>();

        // Identify all blocks containing `CxaEndCatch` reachable from any landing pad
        var padGraph = CollectReachableFromPads(blocks, padBlocks);
        foreach (var bi in padGraph)
        {
            var callsBegin = BlockCallsKind(insns, blocks[bi].Start, blocks[bi].End, classifier, Arm32HelperKind.CxaBeginCatch);
            var callsAssign = BlockCallsKind(insns, blocks[bi].Start, blocks[bi].End, classifier, Arm32HelperKind.IsAssignableFrom);
            var callsEnd = BlockCallsKind(insns, blocks[bi].Start, blocks[bi].End, classifier, Arm32HelperKind.CxaEndCatch);

            if (callsBegin || callsEnd || (!reachableFromEntry.Contains(bi) && callsAssign))
                landingPadBlocks.Add(bi);
        }

        // Parse selector dispatches inside catch pads (`IsAssignableFrom(TypeInfo, ...)` -> `handlerEntry`)
        var selectorHandlers = new Dictionary<long, int>();
        foreach (var bi in padBlocks)
        {
            var isCatchSelectorPad = BlockCallsKind(insns, blocks[bi].Start, blocks[bi].End, classifier, Arm32HelperKind.IsAssignableFrom)
                || blocks[bi].SuccIndices.Any(s => BlockCallsKind(insns, blocks[s].Start, blocks[s].End, classifier, Arm32HelperKind.IsAssignableFrom));

            if (!isCatchSelectorPad)
            {
                // Pure unwind pad (finally) -> see where it jumps after `__cxa_end_catch`
                foreach (var targetBi in FindPostPadTargets(insns, blocks, bi, classifier, vaToBlock))
                    if (reachableFromEntry.Contains(targetBi))
                        finallyCandidates[targetBi] = finallyCandidates.GetValueOrDefault(targetBi) + 1;
                continue;
            }

            var caughtSlot = FindCaughtExFpOffset(insns, blocks[bi].Start, blocks[bi].End);
            var checks = FindCatchTypeChecks(insns, blocks, bi, padGraph, classifier, sym, stubs, module, v16Usages, isThumb);
            foreach (var (catchType, selVal, handlerBlockIdx) in checks)
            {
                if (handlerBlockIdx >= 0 && !reachableFromEntry.Contains(handlerBlockIdx))
                {
                    // Avoid duplicates
                    if (!catches.Any(c => c.EntryBlockIdx == handlerBlockIdx))
                        catches.Add(new CatchClause(catchType, handlerBlockIdx, (int)caughtSlot));
                    selectorHandlers[selVal] = handlerBlockIdx;
                }
            }
        }

        // Also detect selector dispatch blocks (`cmp r0, #K; beq handlerVa`) right after __cxa_end_catch
        for (var i = 0; i < blocks.Count; i++)
        {
            if (reachableFromEntry.Contains(i)) continue;
            if (BlockCallsKind(insns, blocks[i].Start, blocks[i].End, classifier, Arm32HelperKind.CxaEndCatch))
                landingPadBlocks.Add(i);
            foreach (var s in blocks[i].SuccIndices)
            {
                if (!reachableFromEntry.Contains(s) && !landingPadBlocks.Contains(s) && IsSelectorDispatchBlock(insns, blocks[s].Start, blocks[s].End))
                    catchDispatchBlocks.Add(s);
            }
        }

        // Ensure caught handlers themselves are NOT marked as landing pads; find where caught handlers jump (the finally/continuation block).
        foreach (var ch in catches)
        {
            var visited = new HashSet<int>();
            var q = new Queue<int>();
            visited.Add(ch.EntryBlockIdx);
            q.Enqueue(ch.EntryBlockIdx);
            while (q.Count > 0)
            {
                var cur = q.Dequeue();
                foreach (var s in blocks[cur].SuccIndices)
                {
                    if (reachableFromEntry.Contains(s))
                        finallyCandidates[s] = finallyCandidates.GetValueOrDefault(s) + 1;
                    else if (!landingPadBlocks.Contains(s) && !catchDispatchBlocks.Contains(s) && visited.Add(s))
                        q.Enqueue(s);
                }
            }
        }

        if (catches.Count == 0 && finallyCandidates.Count == 0)
            return null;

        // Pick the shared finally/join block (earliest in layout reachable from entry & unwind pad)
        var finallyBlockIdx = finallyCandidates.Count > 0
            ? finallyCandidates.OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key).First().Key
            : -1;

        if (finallyBlockIdx < 0)
            return null;

        // Detect exit-code check + synthetic rethrow block after finally body (`cmp exitVar, #normal; beq ...` followed by `Exception::Raise` unreachable from normal)
        long? exitCodeSlot = null;
        long? exitNormalVal = null;
        var rethrowBlocks = new HashSet<int>();
        var postFinallyIdx = -1;

        // Find the first normal block jumping INTO finallyBlockIdx that stores a constant `exitCode` right before `b finallyBlock`
        for (var bi = 0; bi < finallyBlockIdx; bi++)
        {
            if (!reachableFromEntry.Contains(bi)) continue;
            if (blocks[bi].SuccIndices.Contains(finallyBlockIdx))
            {
                if (TryFindExitCodeStore(insns, blocks[bi].Start, blocks[bi].End, out var slotDisp, out var codeVal))
                {
                    exitCodeSlot = slotDisp;
                    exitNormalVal = codeVal;
                    break;
                }
            }
        }

        // If exitNormalVal is present, walk from finallyBlockIdx to find where `cmp r0, #exitNormalVal` splits into rethrow vs postFinally
        if (exitNormalVal is { } normVal)
        {
            var cur = finallyBlockIdx;
            for (var step = 0; step < 6 && cur >= 0 && cur < blocks.Count; step++)
            {
                if (TryMatchExitCheck(insns, blocks[cur].Start, blocks[cur].End, normVal, vaToBlock, blocks[cur].SuccIndices,
                    out var rethrowCheckIdx, out var normExitIdx))
                {
                    if (normExitIdx >= 0 && normExitIdx < blocks.Count
                        && blocks[normExitIdx].End - blocks[normExitIdx].Start <= 4
                        && TryFindExitCodeStore(insns, blocks[normExitIdx].Start, blocks[normExitIdx].End, out _, out var resetVal)
                        && resetVal == 0
                        && blocks[normExitIdx].SuccIndices.Count == 1)
                    {
                        var resetBlock = normExitIdx;
                        normExitIdx = blocks[normExitIdx].SuccIndices[0];
                        rethrowBlocks.Add(resetBlock);
                    }
                    // Collect all blocks between rethrowCheckIdx and normExitIdx (exclusive)
                    if (rethrowCheckIdx >= 0 && rethrowCheckIdx != normExitIdx)
                    {
                        var rq = new Queue<int>();
                        var rSeen = new HashSet<int> { rethrowCheckIdx };
                        rq.Enqueue(rethrowCheckIdx);
                        while (rq.Count > 0)
                        {
                            var rb = rq.Dequeue();
                            if (rb == normExitIdx) continue;
                            rethrowBlocks.Add(rb);
                            foreach (var s in blocks[rb].SuccIndices)
                                if (s != normExitIdx && rSeen.Add(s)) rq.Enqueue(s);
                        }
                    }
                    postFinallyIdx = normExitIdx;
                    break;
                }
                if (blocks[cur].SuccIndices.Count == 1)
                    cur = blocks[cur].SuccIndices[0];
                else
                    break;
            }
        }

        // If no synthetic rethrow split found and there are catches, finallyBlockIdx itself is the post-try join
        var tryStartIdx = FindTryStartBlock(blocks, reachableFromEntry, finallyBlockIdx, exitCodeSlot);
        if (tryStartIdx < 0 || tryStartIdx >= finallyBlockIdx)
            return null;

        // Order catch clauses from most-specific exception type to catch-all (`System.Exception` / `System.Object`)
        // so specific handlers are never shadowed by a trailing catch-all whose selector happened to be compared first.
        catches.Sort(static (a, b) => CatchSpecificityRank(a.ExceptionType).CompareTo(CatchSpecificityRank(b.ExceptionType)));

        // If no separate finally body exists (postFinallyIdx < 0), then finallyBlockIdx IS post-try continuation (pure try/catch).
        return new EhPlan(
            tryStartIdx,
            finallyBlockIdx,
            postFinallyIdx,
            exitCodeSlot,
            exitNormalVal,
            catches,
            landingPadBlocks,
            catchDispatchBlocks,
            rethrowBlocks);
    }

    private static int FindTryStartBlock(
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        HashSet<int> reachable, int finallyBlockIdx, long? exitCodeSlot)
    {
        // Prefer block after entry/init prologue (block 1 if block 0 is entry/cctor init, else 0 or first reachable non-init block before finally)
        for (var i = 0; i < finallyBlockIdx; i++)
        {
            if (!reachable.Contains(i)) continue;
            if (i == 0 && blocks.Count > 1 && reachable.Contains(1))
                return 1;
            return i;
        }
        return 0;
    }

    private static HashSet<int> CollectReachableFromPads(
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        List<int> seeds)
    {
        var seen = new HashSet<int>();
        var q = new Queue<int>();
        foreach (var s in seeds)
            if (seen.Add(s)) q.Enqueue(s);
        while (q.Count > 0)
        {
            var cur = q.Dequeue();
            foreach (var s in blocks[cur].SuccIndices)
                if (seen.Add(s)) q.Enqueue(s);
        }
        return seen;
    }

    private static IEnumerable<int> FindPostPadTargets(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        int startPad,
        Arm32HelperClassifier classifier,
        Dictionary<ulong, int> vaToBlock)
    {
        var q = new Queue<int>();
        var seen = new HashSet<int> { startPad };
        q.Enqueue(startPad);
        while (q.Count > 0)
        {
            var cur = q.Dequeue();
            if (BlockCallsKind(insns, blocks[cur].Start, blocks[cur].End, classifier, Arm32HelperKind.CxaEndCatch))
            {
                foreach (var s in blocks[cur].SuccIndices) yield return s;
                continue;
            }
            foreach (var s in blocks[cur].SuccIndices)
                if (seen.Add(s)) q.Enqueue(s);
        }
    }

    private static long FindCaughtExFpOffset(IReadOnlyList<Arm32Insn> insns, int start, int end)
    {
        var seenBeginCatch = false;
        for (var i = start; i < end; i++)
        {
            var ins = insns[i];
            if (ins.Mnemonic is "bl" or "blx") { seenBeginCatch = true; continue; }
            if (seenBeginCatch && ins.Mnemonic == "str" && ins.Operands.Contains("[fp,", StringComparison.OrdinalIgnoreCase))
            {
                if (TryParseBracketDisp(ins.Operands, out var d) && i > start && insns[i - 1].Operands.Contains("[r0]", StringComparison.OrdinalIgnoreCase))
                    return d;
            }
        }
        return 0;
    }

    private static List<(TypeSignature? Type, long Selector, int HandlerBlockIdx)> FindCatchTypeChecks(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        int padBlockIdx,
        HashSet<int> padGraph,
        Arm32HelperClassifier classifier,
        NativeSymbolizer sym,
        StubAssemblyBuilder stubs,
        AsmResolver.DotNet.ModuleDefinition module,
        IReadOnlyDictionary<uint, MetadataUsage> v16Usages,
        bool isThumb)
    {
        var results = new List<(TypeSignature?, long, int)>();
        // Walk blocks reachable from padBlockIdx up to CxaEndCatch; collect TypeInfo checks & selector values
        var selToType = new Dictionary<long, TypeSignature?>();
        var endCatchBlocks = new HashSet<int>();
        var q = new Queue<int>();
        var seen = new HashSet<int> { padBlockIdx };
        q.Enqueue(padBlockIdx);
        while (q.Count > 0)
        {
            var cur = q.Dequeue();
            if (BlockCallsKind(insns, blocks[cur].Start, blocks[cur].End, classifier, Arm32HelperKind.CxaEndCatch))
            {
                endCatchBlocks.Add(cur);
                // Check if this block sets selector constant just before CxaEndCatch
                TypeSignature? pendingType = null;
                for (var pi = 0; pi < blocks.Count; pi++)
                {
                    if (blocks[pi].SuccIndices.Contains(cur) && ExtractAssignType(insns, blocks[pi].Start, blocks[pi].End, classifier, sym, stubs, module, v16Usages, isThumb) is { } pt)
                        pendingType = pt;
                }
                var curSel = FindLastMovImm(insns, blocks[cur].Start, blocks[cur].End);
                if (curSel is { } sv)
                    selToType.TryAdd(sv, pendingType);
            }
            if (ExtractAssignType(insns, blocks[cur].Start, blocks[cur].End, classifier, sym, stubs, module, v16Usages, isThumb) is { } typeSig)
            {
                // Immediate successor or `tst r0, #1; beq miss; <hit: movw r0, #K>` path sets selector constant
                var hq = new Queue<(int BlockIdx, int Depth)>();
                var hSeen = new HashSet<int> { cur };
                hq.Enqueue((cur, 0));
                while (hq.Count > 0)
                {
                    var (hb, hd) = hq.Dequeue();
                    if (hb != cur && FindLastMovImm(insns, blocks[hb].Start, blocks[hb].End) is { } kVal
                        && BlockBranchesToCxaEndCatch(insns, blocks, hb, classifier))
                    {
                        selToType[kVal] = typeSig;
                        break;
                    }
                    if (hd >= 4) continue;
                    var lastIn = insns[blocks[hb].End - 1];
                    ulong? beqSkipVa = lastIn.Mnemonic == "beq" && TryParseHexOrDec(lastIn.Operands, out var bv) ? bv : null;
                    foreach (var s in blocks[hb].SuccIndices)
                    {
                        if (!padGraph.Contains(s) || !hSeen.Add(s)) continue;
                        if (beqSkipVa is { } bsv && blocks[s].Va == bsv) continue;
                        if (BlockCallsKind(insns, blocks[s].Start, blocks[s].End, classifier, Arm32HelperKind.CxaEndCatch)) continue;
                        if (ExtractAssignType(insns, blocks[s].Start, blocks[s].End, classifier, sym, stubs, module, v16Usages, isThumb) is not null) continue;
                        hq.Enqueue((s, hd + 1));
                    }
                }
            }
            foreach (var s in blocks[cur].SuccIndices)
                if (padGraph.Contains(s) && seen.Add(s)) q.Enqueue(s);
        }

        // Look at blocks after CxaEndCatch (`cmp r0, #K; beq handlerVa` or fallthrough when no match)
        foreach (var ec in endCatchBlocks)
        {
            var dispatches = CollectSelectorTargets(insns, blocks, ec, selToType);
            results.AddRange(dispatches);
        }
        return results;
    }

    private static IEnumerable<(TypeSignature?, long, int)> CollectSelectorTargets(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        int endCatchBlock,
        Dictionary<long, TypeSignature?> selToType)
    {
        var vaToIdx = new Dictionary<ulong, int>(blocks.Count);
        for (var i = 0; i < blocks.Count; i++) vaToIdx[blocks[i].Va] = i;

        var q = new Queue<int>();
        var seen = new HashSet<int> { endCatchBlock };
        q.Enqueue(endCatchBlock);
        while (q.Count > 0)
        {
            var cur = q.Dequeue();
            var b = blocks[cur];
            long? cmpVal = null;
            for (var i = b.Start; i < b.End; i++)
            {
                if (insns[i].Mnemonic == "cmp" && insns[i].Operands.Contains('#') && TryParseLastImm(insns[i].Operands, out var cv))
                    cmpVal = cv;
                if (insns[i].Mnemonic is "beq" or "b" && cmpVal is { } k && insns[i].Operands.StartsWith("#0x", StringComparison.OrdinalIgnoreCase)
                    && ulong.TryParse(insns[i].Operands.AsSpan(3), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var tVa)
                    && vaToIdx.TryGetValue(tVa, out var targetIdx))
                {
                    if (insns[i].Mnemonic == "beq")
                        yield return (selToType.GetValueOrDefault(k), k, targetIdx);
                }
            }
            // If block ends with `beq` (checked above), fallthrough block could be another selector check or the primary catch body!
            var last = insns[b.End - 1];
            if (last.Mnemonic == "cmp" || IsSelectorDispatchBlock(insns, b.Start, b.End))
            {
                foreach (var s in b.SuccIndices)
                {
                    if (!IsSelectorDispatchBlock(insns, blocks[s].Start, blocks[s].End) && s != endCatchBlock)
                    {
                        // Check if this successor was ALREADY yielded as beq target; if not and it's the else-handler (first catch block when falling through!)
                        var wasBeq = last.Mnemonic == "beq" && ulong.TryParse(last.Operands.AsSpan(3), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var beqVa) && blocks[s].Va == beqVa;
                        if (!wasBeq)
                        {
                            var fallthroughType = selToType.OrderBy(kv => kv.Key).FirstOrDefault().Value;
                            yield return (fallthroughType, selToType.Count > 0 ? selToType.Keys.Min() : -1, s);
                        }
                    }
                    else if (seen.Add(s))
                        q.Enqueue(s);
                }
            }
            else if (cur == endCatchBlock)
            {
                foreach (var s in b.SuccIndices)
                    if (seen.Add(s)) q.Enqueue(s);
            }
        }
    }

    private static bool BlockBranchesToCxaEndCatch(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        int bi,
        Arm32HelperClassifier classifier)
    {
        if (BlockCallsKind(insns, blocks[bi].Start, blocks[bi].End, classifier, Arm32HelperKind.CxaEndCatch)) return true;
        return blocks[bi].SuccIndices.Any(s => BlockCallsKind(insns, blocks[s].Start, blocks[s].End, classifier, Arm32HelperKind.CxaEndCatch));
    }

    private static TypeSignature? ExtractAssignType(
        IReadOnlyList<Arm32Insn> insns, int start, int end,
        Arm32HelperClassifier classifier, NativeSymbolizer sym, StubAssemblyBuilder stubs,
        AsmResolver.DotNet.ModuleDefinition module, IReadOnlyDictionary<uint, MetadataUsage> v16Usages, bool isThumb)
    {
        for (var i = start; i < end; i++)
        {
            var ins = insns[i];
            if (ins.Mnemonic is "bl" or "blx" && TryParseHexOrDec(ins.Operands, out var target) && classifier.Classify(target) == Arm32HelperKind.IsAssignableFrom)
            {
                var rdr = sym.Registration.Reader;
                var poolVals = new Dictionary<string, uint>(StringComparer.OrdinalIgnoreCase);
                uint gotAnchor = 0;
                for (var k = start; k < i; k++)
                {
                    var pk = insns[k];
                    var pcV = isThumb ? ((pk.Address + 4) & ~3UL) : (pk.Address + 8);
                    if (pk.Mnemonic == "ldr" && pk.Operands.Contains("[pc,", StringComparison.OrdinalIgnoreCase) && TryParseBracketDisp(pk.Operands, out var disp))
                    {
                        var comma = pk.Operands.IndexOf(',');
                        if (comma > 0)
                        {
                            var dstReg = pk.Operands[..comma].Trim();
                            var wordVa = unchecked((uint)((long)pcV + disp));
                            if (rdr.IsMapped(wordVa))
                                poolVals[dstReg] = rdr.ReadU32(wordVa);
                        }
                    }
                    else if (pk.Mnemonic == "add" && pk.Operands.Contains(", pc,", StringComparison.OrdinalIgnoreCase))
                    {
                        var parts = pk.Operands.Split(',');
                        if (parts.Length >= 3 && poolVals.TryGetValue(parts[2].Trim(), out var delta))
                            gotAnchor = unchecked((uint)((long)pcV + (int)delta));
                    }
                    else if (pk.Mnemonic == "ldr" && gotAnchor != 0 && pk.Operands.Contains(',') && !pk.Operands.Contains("#"))
                    {
                        // e.g. ldr r0, [r0, r1]
                        var l = pk.Operands.IndexOf('[');
                        var r = pk.Operands.IndexOf(']');
                        if (l > 0 && r > l)
                        {
                            var inside = pk.Operands[(l + 1)..r].Split(',');
                            if (inside.Length == 2 && poolVals.TryGetValue(inside[0].Trim(), out var relOff))
                            {
                                var gotEntry = unchecked((uint)(gotAnchor + (int)relOff));
                                if (sym.TryGetUsage(gotEntry, out var uDirect) && uDirect.Kind == MetadataUsageKind.TypeInfo)
                                    return stubs.ToSig(module, uDirect.Index);
                                if (rdr.IsMapped(gotEntry))
                                {
                                    var dataVa = rdr.ReadU32(gotEntry);
                                    if (v16Usages.TryGetValue(dataVa, out var u16) && u16.Kind == MetadataUsageKind.TypeInfo)
                                        return stubs.ToSig(module, u16.Index);
                                    if (sym.TryGetUsage(dataVa, out var u2) && u2.Kind == MetadataUsageKind.TypeInfo)
                                        return stubs.ToSig(module, u2.Index);
                                }
                            }
                        }
                    }
                }
            }
        }
        return null;
    }

    private static bool IsSelectorDispatchBlock(IReadOnlyList<Arm32Insn> insns, int start, int end)
    {
        for (var i = start; i < end; i++)
            if (insns[i].Mnemonic == "cmp" && i + 1 < end && insns[i + 1].Mnemonic is "beq" or "bne")
                return true;
        return false;
    }

    private static bool BlockCallsKind(IReadOnlyList<Arm32Insn> insns, int start, int end, Arm32HelperClassifier classifier, Arm32HelperKind kind)
    {
        for (var i = start; i < end; i++)
        {
            if (insns[i].Mnemonic is "bl" or "blx" && TryParseHexOrDec(insns[i].Operands, out var target)
                && classifier.Classify(target) == kind)
                return true;
        }
        return false;
    }

    private static long? FindLastMovImm(IReadOnlyList<Arm32Insn> insns, int start, int end)
    {
        long? last = null;
        for (var i = start; i < end; i++)
            if (insns[i].Mnemonic is "movw" or "mov" && TryParseLastImm(insns[i].Operands, out var v))
                last = v;
        return last;
    }

    private static bool TryFindExitCodeStore(IReadOnlyList<Arm32Insn> insns, int start, int end, out long disp, out long val)
    {
        disp = 0; val = 0;
        long? imm = null;
        for (var i = start; i < end; i++)
        {
            var m = insns[i].Mnemonic;
            if (m is "movw" or "mov" && insns[i].Operands.StartsWith("r0,", StringComparison.OrdinalIgnoreCase) && TryParseLastImm(insns[i].Operands, out var v))
                imm = v;
            else if (m == "str" && insns[i].Operands.StartsWith("r0, [fp,", StringComparison.OrdinalIgnoreCase) && imm is { } iv && TryParseBracketDisp(insns[i].Operands, out var d))
            {
                disp = d;
                val = iv;
                return true;
            }
        }
        return false;
    }

    private static bool TryMatchExitCheck(
        IReadOnlyList<Arm32Insn> insns, int start, int end, long normVal,
        Dictionary<ulong, int> vaToBlock, IReadOnlyList<int> succs,
        out int rethrowCheckIdx, out int normExitIdx)
    {
        rethrowCheckIdx = -1;
        normExitIdx = -1;
        for (var i = start; i < end - 1; i++)
        {
            if (insns[i].Mnemonic == "cmp" && TryParseLastImm(insns[i].Operands, out var v) && v == normVal
                && insns[i + 1].Mnemonic == "bne" && TryParseHexOrDec(insns[i + 1].Operands, out var bneVa)
                && vaToBlock.TryGetValue(bneVa, out var rIdx))
            {
                rethrowCheckIdx = rIdx;
                // Find the `beq` or branch-after-check target
                if (i + 3 < end && insns[i + 3].Mnemonic == "b" && TryParseHexOrDec(insns[i + 3].Operands, out var normVa) && vaToBlock.TryGetValue(normVa, out var nIdx))
                    normExitIdx = nIdx;
                else if (succs.FirstOrDefault(s => s != rIdx) is var other && other >= 0)
                    normExitIdx = other;
                return true;
            }
        }
        return false;
    }

    private static int CatchSpecificityRank(TypeSignature? type) => type?.FullName switch
    {
        null or "System.Object" => 2,
        "System.Exception" => 1,
        _ => 0,
    };

    private static bool TryParseBracketDisp(string ops, out long disp)
    {
        disp = 0;
        var l = ops.IndexOf('[');
        var r = ops.IndexOf(']');
        if (l < 0 || r <= l) return false;
        var inner = ops[(l + 1)..r];
        var comma = inner.IndexOf(',');
        if (comma < 0) return true;
        return TryParseSignedImm(inner.AsSpan(comma + 1), out disp);
    }

    private static bool TryParseLastImm(string ops, out long val)
    {
        val = 0;
        var comma = ops.LastIndexOf(',');
        if (comma < 0) return false;
        return TryParseSignedImm(ops.AsSpan(comma + 1), out val);
    }

    private static bool TryParseHexOrDec(ReadOnlySpan<char> span, out ulong value)
    {
        span = span.Trim();
        if (span.StartsWith("#")) span = span[1..].Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            return ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out value);
        return ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }

    private static bool TryParseSignedImm(ReadOnlySpan<char> span, out long val)
    {
        val = 0;
        span = span.Trim();
        if (span.StartsWith("#")) span = span[1..].Trim();
        var neg = span.StartsWith("-");
        if (neg) span = span[1..];
        var ok = span.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? long.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out val)
            : long.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out val);
        if (ok && neg) val = -val;
        return ok;
    }
}
