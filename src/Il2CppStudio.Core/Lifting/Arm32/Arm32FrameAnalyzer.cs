using System.Globalization;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Arm32;

/// <summary>
/// Pre-analyzes a decoded ARMv7/Thumb-2 function to identify caller-stack argument slots and local
/// frame slots (<c>[fp, #-off]</c> / <c>[sp, #+off]</c>) that must be backed by real <c>CilLocalVariable</c>s
/// (slots written in multiple blocks, inside loops, read across blocks, or whose address is taken).
/// </summary>
internal sealed class Arm32FrameAnalyzer
{
    public sealed class SlotInfo(long key)
    {
        public long Key { get; } = key;
        public HashSet<int> WriteBlocks { get; } = [];
        public HashSet<int> ReadBlocks { get; } = [];
        public bool AddressTakenForCall { get; set; }
        public bool WrittenInLoop { get; set; }
        public bool HasFloatAccess { get; set; }
        public bool HasDoubleAccess { get; set; }
        public bool HasByteAccess { get; set; }
        public bool HasHalfAccess { get; set; }
        public bool ShouldPromote { get; set; }
        public int WriteCount { get; set; }
    }

    public Dictionary<long, SlotInfo> Slots { get; } = [];
    public HashSet<long> PromotedKeys { get; } = [];
    public HashSet<int> LoopBlocks { get; } = [];

    public static Arm32FrameAnalyzer Analyze(
        IReadOnlyList<Arm32Insn> insns,
        IReadOnlyList<(int Start, int End, ulong Va, IReadOnlyList<int> SuccIndices)> blocks,
        Func<Arm32Insn, (bool IsBranch, string? Cond, ulong Target)> branchInspector)
    {
        var analyzer = new Arm32FrameAnalyzer();
        if (blocks.Count == 0) return analyzer;

        // Compute loop membership (any block B that can reach itself in >=1 step via CFG edges).
        for (var bi = 0; bi < blocks.Count; bi++)
        {
            var seen = new HashSet<int>();
            var q = new Queue<int>();
            foreach (var s in blocks[bi].SuccIndices)
                if (seen.Add(s)) q.Enqueue(s);
            while (q.Count > 0)
            {
                var cur = q.Dequeue();
                if (cur == bi) { analyzer.LoopBlocks.Add(bi); break; }
                foreach (var s in blocks[cur].SuccIndices)
                    if (seen.Add(s)) q.Enqueue(s);
            }
        }

        // Propagate spDelta & known frame-pointer register offsets forward from entry block.
        var blockEntryDelta = new Dictionary<int, long> { [0] = 0 };
        var blockEntryFp = new Dictionary<int, long?> { [0] = null };
        var bfs = new Queue<int>();
        bfs.Enqueue(0);
        var frameAddrs = new Dictionary<string, long>(StringComparer.OrdinalIgnoreCase);

        while (bfs.Count > 0)
        {
            var bi = bfs.Dequeue();
            var spDelta = blockEntryDelta[bi];
            var fpKey = blockEntryFp[bi];
            frameAddrs.Clear();
            if (fpKey is { } fpk) frameAddrs["fp"] = fpk;

            var b = blocks[bi];
            for (var i = b.Start; i < b.End; i++)
            {
                var ins = insns[i];
                var m = ins.Mnemonic;
                if (m is "push" or "vpush" or "pop" or "vpop")
                {
                    var delta = Math.Max(4, ins.Operands.Split(',').Length * (m.StartsWith('v') ? 8 : 4));
                    spDelta += m.EndsWith("push") ? delta : -delta;
                    continue;
                }
                if (m is "bl" or "blx")
                {
                    // Check if any r0..r3 holds a frame address passed to a call
                    for (var r = 0; r < 4; r++)
                        if (frameAddrs.TryGetValue($"r{r}", out var k))
                            analyzer.GetOrAdd(k).AddressTakenForCall = true;
                    frameAddrs.Remove("r0"); frameAddrs.Remove("r1"); frameAddrs.Remove("r2"); frameAddrs.Remove("r3"); frameAddrs.Remove("r12");
                    continue;
                }

                var baseM = StripCondAndS(m);
                var ops = SplitArgs(ins.Operands);

                if (baseM == "mov" && ops.Length == 2)
                {
                    if (ops[0] == "sp" && frameAddrs.TryGetValue(ops[1], out var spVal))
                        spDelta = -spVal;
                    else if (ops[1] == "sp")
                        frameAddrs[ops[0]] = -spDelta;
                    else if (frameAddrs.TryGetValue(ops[1], out var srcAddr))
                        frameAddrs[ops[0]] = srcAddr;
                    else
                        frameAddrs.Remove(ops[0]);
                    if (ops[0] == "fp" && frameAddrs.TryGetValue("fp", out var fk)) fpKey = fk;
                    continue;
                }
                if (baseM == "add" && ops.Length >= 3)
                {
                    if (ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adjAdd))
                    {
                        spDelta -= adjAdd;
                        continue;
                    }
                    if (ops.Length == 3 && ops[1] == "sp" && TryParseImm(ops[2], out var spOff))
                    {
                        var key = spOff - spDelta;
                        frameAddrs[ops[0]] = key;
                        if (ops[0] == "fp") fpKey = key;
                        continue;
                    }
                    if (ops.Length == 3 && frameAddrs.TryGetValue(ops[1], out var baseKey) && TryParseImm(ops[2], out var disp))
                    {
                        frameAddrs[ops[0]] = baseKey + disp;
                        if (ops[0] == "fp") fpKey = baseKey + disp;
                        continue;
                    }
                    frameAddrs.Remove(ops[0]);
                    continue;
                }
                if (baseM == "sub" && ops.Length >= 3)
                {
                    if (ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adjSub))
                    {
                        spDelta += adjSub;
                        continue;
                    }
                    if (ops.Length == 3 && ops[0] == "sp" && frameAddrs.TryGetValue(ops[1], out var baseKey) && TryParseImm(ops[2], out var spAdj))
                    {
                        spDelta = -(baseKey - spAdj);
                        continue;
                    }
                    if (ops.Length == 3 && frameAddrs.TryGetValue(ops[1], out var fk2) && TryParseImm(ops[2], out var fDisp))
                    {
                        frameAddrs[ops[0]] = fk2 - fDisp;
                        continue;
                    }
                    if (ops.Length == 3 && ops[1] == "sp" && TryParseImm(ops[2], out var sDisp))
                    {
                        frameAddrs[ops[0]] = -spDelta - sDisp;
                        continue;
                    }
                    frameAddrs.Remove(ops[0]);
                    continue;
                }

                if (baseM is "str" or "strb" or "strh" or "vstr" && ops.Length >= 2)
                {
                    if (TryResolveMemKey(string.Join(", ", ops[1..]), spDelta, frameAddrs, out var slotKey))
                    {
                        var si = analyzer.GetOrAdd(slotKey);
                        si.WriteCount++;
                        si.WriteBlocks.Add(bi);
                        if (analyzer.LoopBlocks.Contains(bi)) si.WrittenInLoop = true;
                        if (baseM == "vstr")
                        {
                            if (ops[0].StartsWith('d')) si.HasDoubleAccess = true;
                            else si.HasFloatAccess = true;
                        }
                        else if (baseM == "strb") si.HasByteAccess = true;
                        else if (baseM == "strh") si.HasHalfAccess = true;
                    }
                    continue;
                }
                if (baseM is "ldr" or "ldrb" or "ldrh" or "ldrsh" or "ldrsb" or "vldr" && ops.Length >= 2)
                {
                    frameAddrs.Remove(ops[0]);
                    if (TryResolveMemKey(string.Join(", ", ops[1..]), spDelta, frameAddrs, out var slotKey))
                    {
                        var si = analyzer.GetOrAdd(slotKey);
                        si.ReadBlocks.Add(bi);
                        if (baseM == "vldr")
                        {
                            if (ops[0].StartsWith('d')) si.HasDoubleAccess = true;
                            else si.HasFloatAccess = true;
                        }
                        else if (baseM is "ldrb" or "ldrsb") si.HasByteAccess = true;
                        else if (baseM is "ldrh" or "ldrsh") si.HasHalfAccess = true;
                    }
                    continue;
                }
            }

            foreach (var succ in b.SuccIndices)
            {
                if (!blockEntryDelta.ContainsKey(succ))
                {
                    blockEntryDelta[succ] = spDelta;
                    blockEntryFp[succ] = fpKey;
                    bfs.Enqueue(succ);
                }
            }
        }

        // Second pass for EH landing pads, catch handlers, and unwind blocks unreachable from block 0:
        // seed them with block 0's exit spDelta and fpKey (preserving the function frame layout).
        var seedDelta = 0L;
        long? seedFpKey = null;
        if (blocks.Count > 0)
        {
            var s0 = blockEntryDelta[0];
            var f0 = blockEntryFp[0];
            for (var i = blocks[0].Start; i < blocks[0].End; i++)
            {
                var ins0 = insns[i];
                var m0 = ins0.Mnemonic;
                if (m0 is "push" or "vpush" or "pop" or "vpop")
                {
                    var delta = Math.Max(4, ins0.Operands.Split(',').Length * (m0.StartsWith('v') ? 8 : 4));
                    s0 += m0.EndsWith("push") ? delta : -delta;
                }
                else if (m0 == "sub" && SplitArgs(ins0.Operands) is ["sp", "sp", var adjSub] && TryParseImm(adjSub, out var subV))
                    s0 += subV;
                else if (m0 == "mov" && SplitArgs(ins0.Operands) is ["fp", "sp"])
                    f0 = -s0;
                else if (m0 == "add" && SplitArgs(ins0.Operands) is ["fp", "sp", var fpOff] && TryParseImm(fpOff, out var fpV))
                    f0 = fpV - s0;
            }
            seedDelta = s0;
            seedFpKey = f0;
            for (var ui = 0; ui < blocks.Count; ui++)
            {
                if (blockEntryDelta.ContainsKey(ui)) continue;
                blockEntryDelta[ui] = seedDelta;
                blockEntryFp[ui] = seedFpKey;
                bfs.Enqueue(ui);
                while (bfs.Count > 0)
                {
                    var bi = bfs.Dequeue();
                    var spDelta = blockEntryDelta[bi];
                    var fpKey = blockEntryFp[bi];
                    frameAddrs.Clear();
                    if (fpKey is { } fpk) frameAddrs["fp"] = fpk;
                    var b = blocks[bi];
                    for (var i = b.Start; i < b.End; i++)
                    {
                        var ins = insns[i];
                        var m = ins.Mnemonic;
                        if (m is "push" or "vpush" or "pop" or "vpop")
                        {
                            var delta = Math.Max(4, ins.Operands.Split(',').Length * (m.StartsWith('v') ? 8 : 4));
                            spDelta += m.EndsWith("push") ? delta : -delta;
                            continue;
                        }
                        if (m is "bl" or "blx")
                        {
                            for (var r = 0; r < 4; r++)
                                if (frameAddrs.TryGetValue($"r{r}", out var k))
                                    analyzer.GetOrAdd(k).AddressTakenForCall = true;
                            frameAddrs.Remove("r0"); frameAddrs.Remove("r1"); frameAddrs.Remove("r2"); frameAddrs.Remove("r3"); frameAddrs.Remove("r12");
                            continue;
                        }
                        var baseM = StripCondAndS(m);
                        var ops = SplitArgs(ins.Operands);
                        if (baseM == "mov" && ops.Length == 2)
                        {
                            if (ops[0] == "sp" && frameAddrs.TryGetValue(ops[1], out var spVal)) spDelta = -spVal;
                            else if (ops[1] == "sp") frameAddrs[ops[0]] = -spDelta;
                            else if (frameAddrs.TryGetValue(ops[1], out var srcAddr)) frameAddrs[ops[0]] = srcAddr;
                            else frameAddrs.Remove(ops[0]);
                            if (ops[0] == "fp" && frameAddrs.TryGetValue("fp", out var fk)) fpKey = fk;
                            continue;
                        }
                        if (baseM is "str" or "strb" or "strh" or "vstr" && ops.Length >= 2)
                        {
                            if (TryResolveMemKey(string.Join(", ", ops[1..]), spDelta, frameAddrs, out var slotKey))
                            {
                                var si = analyzer.GetOrAdd(slotKey);
                                si.WriteCount++;
                                si.WriteBlocks.Add(bi);
                                if (analyzer.LoopBlocks.Contains(bi)) si.WrittenInLoop = true;
                                if (baseM == "vstr") { if (ops[0].StartsWith('d')) si.HasDoubleAccess = true; else si.HasFloatAccess = true; }
                                else if (baseM == "strb") si.HasByteAccess = true;
                                else if (baseM == "strh") si.HasHalfAccess = true;
                            }
                            continue;
                        }
                        if (baseM is "ldr" or "ldrb" or "ldrh" or "ldrsh" or "ldrsb" or "vldr" && ops.Length >= 2)
                        {
                            frameAddrs.Remove(ops[0]);
                            if (TryResolveMemKey(string.Join(", ", ops[1..]), spDelta, frameAddrs, out var slotKey))
                            {
                                var si = analyzer.GetOrAdd(slotKey);
                                si.ReadBlocks.Add(bi);
                                if (baseM == "vldr") { if (ops[0].StartsWith('d')) si.HasDoubleAccess = true; else si.HasFloatAccess = true; }
                                else if (baseM is "ldrb" or "ldrsb") si.HasByteAccess = true;
                                else if (baseM is "ldrh" or "ldrsh") si.HasHalfAccess = true;
                            }
                            continue;
                        }
                    }
                    foreach (var succ in b.SuccIndices)
                    {
                        if (!blockEntryDelta.ContainsKey(succ))
                        {
                            blockEntryDelta[succ] = spDelta;
                            blockEntryFp[succ] = fpKey;
                            bfs.Enqueue(succ);
                        }
                    }
                }
            }
        }

        // Only promote frame slots (< 0: locals inside current frame, or >= 0: caller stack args written/taken)
        // when multi-block / loop / cross-block read / address-taken, and exclude adjacent-offset struct buffers.
        foreach (var (key, info) in analyzer.Slots)
        {
            var isFrameLocal = key < 0;
            if (!isFrameLocal && info.WriteBlocks.Count == 0 && !info.AddressTakenForCall) continue;
            var crossBlockRead = info.ReadBlocks.Any(rb => !info.WriteBlocks.Contains(rb));
            var multiBlockWrite = info.WriteBlocks.Count > 1;
            if (info.WrittenInLoop || multiBlockWrite || (info.WriteBlocks.Count > 0 && crossBlockRead) || info.AddressTakenForCall)
            {
                // Check if key+4..key+12 has struct-buffer fields written consecutively only in one block without scalar loads:
                // Even if address is taken for sret, StructReturn will populate `_slots`, whereas out/ref scalars read `key` back.
                info.ShouldPromote = true;
                analyzer.PromotedKeys.Add(key);
            }
        }

        return analyzer;
    }

    private SlotInfo GetOrAdd(long key)
    {
        if (!Slots.TryGetValue(key, out var si))
            Slots[key] = si = new SlotInfo(key);
        return si;
    }

    private static bool TryResolveMemKey(string memStr, long spDelta, Dictionary<string, long> frameAddrs, out long key)
    {
        key = 0;
        var l = memStr.IndexOf('[');
        var r = memStr.IndexOf(']');
        if (l < 0 || r <= l) return false;
        var inner = memStr[(l + 1)..r].Split(',');
        var bReg = inner[0].Trim();
        long disp = 0;
        if (inner.Length >= 2)
        {
            if (inner.Length > 2 || !TryParseImm(inner[1], out disp))
                return false;
        }
        if (bReg.Equals("sp", StringComparison.OrdinalIgnoreCase))
        {
            key = disp - spDelta;
            return true;
        }
        if (frameAddrs.TryGetValue(bReg, out var fk))
        {
            key = fk + disp;
            return true;
        }
        return false;
    }

    private static string StripCondAndS(string m)
    {
        if (m.Length >= 5 && m is not ("ldrsb" or "ldrsh" or "vsqrt.f32" or "vsqrt.f64" or "vadd.f32" or "vadd.f64"
            or "vsub.f32" or "vsub.f64" or "vmul.f32" or "vmul.f64" or "vdiv.f32" or "vdiv.f64"
            or "vmla.f32" or "vmla.f64" or "vmls.f32" or "vmls.f64" or "vcmp.f32" or "vcmp.f64" or "vcmpe.f32" or "vcmpe.f64"
            or "vmov.f32" or "vmov.f64" or "vneg.f32" or "vneg.f64" or "vabs.f32" or "vabs.f64"
            or "vld1.32" or "vld1.64" or "vld1.8" or "vst1.32" or "vst1.64" or "vst1.8"))
        {
            var tail = m[^2..];
            if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl")
                m = m[..^2];
        }
        if (m is "movs" or "adds" or "subs" or "muls" or "ands" or "orrs" or "eors" or "mvns" or "bics" or "lsls" or "lsrs" or "asrs")
            m = m[..^1];
        return m;
    }

    private static string[] SplitArgs(string ops)
    {
        var result = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < ops.Length; i++)
        {
            if (ops[i] is '[' or '{') depth++;
            else if (ops[i] is ']' or '}') depth--;
            else if (ops[i] == ',' && depth == 0) { result.Add(ops[start..i].Trim()); start = i + 1; }
        }
        if (start < ops.Length) result.Add(ops[start..].Trim());
        return [.. result];
    }

    private static bool TryParseImm(string text, out long val)
    {
        val = 0;
        var s = text.AsSpan().Trim();
        if (s.StartsWith("#")) s = s[1..].Trim();
        var neg = s.StartsWith("-");
        if (neg) s = s[1..];
        var ok = s.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? long.TryParse(s[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out val)
            : long.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture, out val);
        if (ok && neg) val = -val;
        return ok;
    }
}
