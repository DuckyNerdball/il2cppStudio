using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>A non-metadata function proven identical to a metadata method body.</summary>
public sealed record InlineCopyMatch(ulong Va, NativeSymbol Original, int Instructions);

/// <summary>
/// Identifies out-of-line copies of managed methods (IL2CPP emits <c>Method_mXXXX_inline</c> functions into each
/// translation unit; MSVC keeps some out of line) by matching their normalized instruction stream against every
/// metadata method body. Only exact fingerprint matches are accepted, and only when exactly one metadata method
/// matches: two distinct methods with the same fingerprint make the copy's identity ambiguous, so it is left as
/// visible native residue instead of being attributed to a guessed winner.
/// </summary>
public static class InlineCopyMatcher
{
    public static IReadOnlyList<InlineCopyMatch> Match(NativeSymbolizer sym, X64Disassembler disasm, IEnumerable<ulong> candidates, IDiagnosticSink sink, RuntimeHelperMap? map = null)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        var wanted = candidates.Distinct().Order().ToList();
        if (wanted.Count == 0) return [];

        // Fingerprint the candidates first; only metadata bodies with a matching instruction count are fingerprinted.
        // A body whose bounds exceed the disassembly cap is truncated and rejected below either way, so
        // bounds alone decide that case without decoding a single instruction.
        var candidatePrints = new ConcurrentDictionary<ulong, (string Print, int Count, int BodyBytes, ulong Hash)>();
        Parallel.ForEach(
            wanted,
            () => new List<Instruction>(256),
            (va, _, scratch) =>
            {
                if (!BoundsMayMatch(BoundsLength(sym, va), minBodyBytes: 0)) return scratch;
                var fn = disasm.DisassembleInto(va, MaxBodyBytes, scratch);
                var (bodyCount, bodyBytes) = MeasureBody(fn.Instructions);
                if (fn.Truncated || bodyCount < 3) return scratch;
                candidatePrints[va] = (FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa), bodyCount, bodyBytes,
                    FunctionFingerprint.ComputeHash(fn.Instructions, fn.StartVa, fn.EndVa));
                return scratch;
            },
            static _ => { });
        var byPrint = candidatePrints.GroupBy(c => c.Value.Print).ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        // Exact prefilters for the originals sweep: equal fingerprints imply
        // equal (instruction count, body bytes) and equal fingerprint hash, so
        // bodies failing either cannot match and skip the string build; hash
        // hits are still verified with the full fingerprint below.
        var shapes = candidatePrints.Values.Select(v => (v.Count, v.BodyBytes)).ToHashSet();
        var candidateHashes = new HashSet<ulong>();
        foreach (var (_, print) in candidatePrints)
            candidateHashes.Add(print.Hash);
        var candidateMs = sw.ElapsedMilliseconds;
        // Equal fingerprints mean equal instruction forms, hence equal body byte lengths; an
        // original shorter than every candidate body cannot match, whatever its padding.
        var minBodyBytes = candidatePrints.Count == 0 ? int.MaxValue : candidatePrints.Values.Min(v => v.BodyBytes);

        var matches = new ConcurrentBag<InlineCopyMatch>();
        var originals = sym.Map.Symbols.Values.Where(s => !candidatePrints.ContainsKey(s.Va)).OrderBy(s => s.Va).ToList();
        Parallel.ForEach(
            originals,
            () => new List<Instruction>(256),
            (s, _, scratch) =>
            {
                if (!BoundsMayMatch(BoundsLength(sym, s.Va), minBodyBytes)) return scratch;
                var fn = disasm.DisassembleInto(s.Va, MaxBodyBytes, scratch);
                if (fn.Truncated) return scratch;
                var (bodyCount, bodyBytes) = MeasureBody(fn.Instructions);
                if (!shapes.Contains((bodyCount, bodyBytes))) return scratch;
                if (!candidateHashes.Contains(FunctionFingerprint.ComputeHash(fn.Instructions, fn.StartVa, fn.EndVa))) return scratch;
                var print = FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa);
                if (byPrint.TryGetValue(print, out var copies))
                    foreach (var c in copies) matches.Add(new InlineCopyMatch(c, s, bodyCount));
                return scratch;
            },
            static _ => { });

        // One original per copy, and only when the fingerprint identifies a single method. Identical-code
        // folding can give several distinct originals with the same fingerprint; picking any of them (by name
        // length or list order) would attribute the copy to a method it may not be.
        var originalsMs = sw.ElapsedMilliseconds - candidateMs;
        long calleeMs = 0, thunkMs = 0, wrapperMs = 0, genericMs = 0;
        var result = matches.GroupBy(m => m.Va)
            .Select(g => ChooseOriginal(g))
            .OfType<InlineCopyMatch>()
            .OrderBy(m => m.Va)
            .ToList();
        if (map is not null)
        {
            var matchedVas = result.Select(m => m.Va).ToHashSet();
            var unmatched = wanted.Where(va => !matchedVas.Contains(va)).ToList();
            var tPhase = sw.ElapsedMilliseconds;
            result.AddRange(InlinedCalleeMatcher.Match(sym, disasm, map, unmatched));
            calleeMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            var stillUnmatched = unmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(AdjustorThunkMatcher.Match(sym, disasm, stillUnmatched));
            thunkMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            stillUnmatched = stillUnmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(MatchForwardingWrappers(sym, disasm, stillUnmatched));
            wrapperMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            stillUnmatched = stillUnmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(GenericSpecCopyMatcher.Match(sym, disasm, map, stillUnmatched,
                extraCallers: result.Select(m => m.Va).ToList()));
            genericMs = sw.ElapsedMilliseconds - tPhase;
        }
        result.Sort((a, b) => a.Va.CompareTo(b.Va));
        var imageBase = sym.Registration.Reader.ImageBase;
        foreach (var m in result)
            sink.Debug(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
                $"sub_{m.Va - imageBase:X} is an out-of-line copy of {m.Original.DisplayName} ({m.Instructions} instructions, exact fingerprint match)",
                new() { Rva = m.Va - imageBase });
        sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
            $"Matched {result.Count} of {wanted.Count} non-metadata call targets to managed method bodies in {sw.Elapsed.TotalSeconds:F1}s " +
            $"(candidates {candidateMs}ms, originals {originalsMs}ms, callee {calleeMs}ms, thunk {thunkMs}ms, wrapper {wrapperMs}ms, generic {genericMs}ms).");
        return result;
    }

    /// <summary>The single original a fingerprint identifies, or null when distinct methods match equally:
    /// the copy's identity is then ambiguous and must not be guessed.</summary>
    internal static InlineCopyMatch? ChooseOriginal(IEnumerable<InlineCopyMatch> matches)
    {
        // Matches arrive from a parallel sweep in completion order; when one
        // identity is proven at several addresses the lowest address wins so
        // the choice does not follow thread timing.
        InlineCopyMatch? chosen = null;
        foreach (var m in matches)
        {
            if (chosen is null) { chosen = m; continue; }
            if (m.Original.MethodIndex != chosen.Original.MethodIndex
                || m.Original.MethodSpecIndex != chosen.Original.MethodSpecIndex)
                return null;
            if (m.Original.Va < chosen.Original.Va) chosen = m;
        }
        return chosen;
    }

    /// <summary>Disassembly cap for copy matching; bodies beyond it are declined as truncated.</summary>
    internal const int MaxBodyBytes = 0x2000;

    private static ulong BoundsLength(NativeSymbolizer sym, ulong va)
    {
        var (start, end) = sym.Map.GetFunctionBounds(va, MaxBodyBytes);
        return end > start ? end - start : 0;
    }

    /// <summary>
    /// Whether a function of <paramref name="boundsLength"/> bytes can possibly fingerprint-match a
    /// candidate: bounds past the disassembly cap truncate (and decline) regardless, and bounds
    /// shorter than the smallest candidate body cannot contain an equal-length body. Both skips
    /// are exact — they only avoid decoding bodies the matcher would reject anyway.
    /// </summary>
    internal static bool BoundsMayMatch(ulong boundsLength, int minBodyBytes) =>
        boundsLength <= MaxBodyBytes && boundsLength >= (ulong)Math.Max(0, minBodyBytes);

    private static (int BodyCount, int BodyBytes) MeasureBody(IReadOnlyList<Instruction> ins)
    {
        int count = 0, bytes = 0;
        for (var i = 0; i < ins.Count; i++)
        {
            if (ins[i].Mnemonic == Mnemonic.Int3) continue;
            count++;
            bytes += ins[i].Length;
        }
        return (count, bytes);
    }

    private static IReadOnlyList<InlineCopyMatch> MatchForwardingWrappers(
        NativeSymbolizer sym, X64Disassembler disasm, IReadOnlyList<ulong> unmatched)
    {
        var matches = new List<InlineCopyMatch>();
        foreach (var va in unmatched)
        {
            var fn = disasm.Disassemble(va, 0x200);
            if (fn.Truncated || fn.Instructions.Count is < 3 or > 25) continue;
            if (!IsSideEffectFreeForwardingWrapper(fn.Instructions, fn.StartVa, fn.EndVa, out var target)) continue;
            // The target itself must be a single identified method; a folded address with several
            // candidates does not identify which method the wrapper forwards to.
            var candidates = sym.Map.CandidatesAt(target);
            if (candidates.Count != 1) continue;
            matches.Add(new InlineCopyMatch(va, candidates[0], fn.Instructions.Count));
        }
        return matches;
    }

    // Argument registers across the supported ABIs (Win64 RCX/RDX/R8/R9, SysV RDI/RSI/RDX/RCX/R8/R9, XMM0-3).
    private static readonly Register[] ArgumentRegisters =
        [Register.RCX, Register.RDX, Register.R8, Register.R9, Register.RDI, Register.RSI,
         Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3];

    // Registers a callee must preserve for its caller on at least one supported ABI.
    private static readonly Register[] CalleeSavedRegisters =
        [Register.RBX, Register.RBP, Register.RSI, Register.RDI,
         Register.R12, Register.R13, Register.R14, Register.R15,
         Register.XMM6, Register.XMM7, Register.XMM8, Register.XMM9, Register.XMM10, Register.XMM11,
         Register.XMM12, Register.XMM13, Register.XMM14, Register.XMM15];

    /// <summary>
    /// Whether a function is provably nothing but a forward to one direct target: a single call/jump to
    /// <paramref name="target"/>, argument registers reaching the transfer with their incoming values,
    /// callee-saved registers restored, and no other observable effect. Only frame stores, register
    /// save/restore and identity-preserving shuffles are allowed; any other store, any value-changing
    /// argument write, any memory read outside the frame, and any unrecognized instruction declines.
    /// A wrapper that increments a counter or rewrites an argument before forwarding is not a copy of
    /// its target and must stay visible residue.
    /// </summary>
    internal static bool IsSideEffectFreeForwardingWrapper(
        IReadOnlyList<Instruction> ins, ulong start, ulong end, out ulong target)
    {
        target = 0;
        // Provenance token per register: the register its current value came from, or a marker for a
        // value that is not any incoming register (constant, frame address, loaded data, ...).
        var provenance = new Dictionary<Register, string>();
        foreach (var r in ArgumentRegisters.Concat(CalleeSavedRegisters).Append(Register.RAX))
            provenance[r] = r.ToString();
        var frameSlots = new Dictionary<long, string>();
        var pushStack = new List<string>();
        long rspDelta = 0;
        var transferred = false;   // the single call/jump to the target has been seen
        var terminated = false;    // ret, or the tail jump: only trap padding may follow

        string ProvenanceOf(Register r) =>
            provenance.TryGetValue(BlockGraph.Normalize(r), out var p) ? p : "other";

        bool IdentityPreserved(IEnumerable<Register> regs) =>
            regs.All(r => ProvenanceOf(r) == r.ToString());

        for (var idx = 0; idx < ins.Count; idx++)
        {
            var i = ins[idx];
            if (i.Mnemonic == Mnemonic.Int3)
            {
                // Trap padding is only inert after the function has terminated; a reachable trap is an effect.
                if (!terminated) return false;
                continue;
            }
            if (terminated) return false;
            if (i.FlowControl is FlowControl.ConditionalBranch or FlowControl.IndirectBranch or FlowControl.IndirectCall)
                return false;

            switch (i.Mnemonic)
            {
                case Mnemonic.Nop:
                    break;
                case Mnemonic.Push when i.Op0Kind == OpKind.Register:
                {
                    // Before the transfer a push is either a callee-saved save or a stack argument;
                    // only a save is provably inert, since stack-argument positions are not modeled.
                    var pushed = ProvenanceOf(i.Op0Register);
                    if (!transferred && !CalleeSavedRegisters.Any(r => r.ToString() == pushed)) return false;
                    pushStack.Add(pushed);
                    rspDelta -= 8;
                    break;
                }
                case Mnemonic.Pop when i.Op0Kind == OpKind.Register:
                {
                    if (pushStack.Count == 0) return false;
                    var saved = pushStack[^1];
                    pushStack.RemoveAt(pushStack.Count - 1);
                    rspDelta += 8;
                    provenance[BlockGraph.Normalize(i.Op0Register)] = saved;
                    break;
                }
                case Mnemonic.Sub or Mnemonic.Add
                    when i.Op0Kind == OpKind.Register && BlockGraph.Normalize(i.Op0Register) == Register.RSP
                         && i.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32 or OpKind.Immediate8:
                    rspDelta += i.Mnemonic == Mnemonic.Sub ? -(long)i.GetImmediate(1) : (long)i.GetImmediate(1);
                    break;
                case Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movsd or Mnemonic.Movss
                    or Mnemonic.Movdqa or Mnemonic.Movdqu:
                {
                    if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register)
                    {
                        // A partial-width move into an argument register does not preserve its value
                        // unless it is a full-width identity shuffle.
                        var dst = BlockGraph.Normalize(i.Op0Register);
                        provenance[dst] = i.Op0Register.GetFullRegister() == i.Op0Register
                            || dst is >= Register.XMM0 and <= Register.XMM15
                            ? ProvenanceOf(i.Op1Register)
                            : "other";
                    }
                    else if (i.Op0Kind == OpKind.Memory && IsFrameMemory(i, out var storeKey)
                             && i.Op1Kind == OpKind.Register)
                    {
                        // A frame store before the transfer may be a stack argument; only an incoming
                        // register value stored unchanged is provably inert.
                        var stored = ProvenanceOf(i.Op1Register);
                        if (!transferred && stored == "other") return false;
                        frameSlots[storeKey - rspDelta] = stored;
                    }
                    else if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                             && IsFrameMemory(i, out var loadKey))
                    {
                        provenance[BlockGraph.Normalize(i.Op0Register)] =
                            frameSlots.GetValueOrDefault(loadKey - rspDelta, "other");
                    }
                    else return false;
                    break;
                }
                case Mnemonic.Lea when i.Op0Kind == OpKind.Register && i.OpCount >= 2:
                {
                    var dst = BlockGraph.Normalize(i.Op0Register);
                    // lea reg, [reg] is an identity shuffle; any displacement/index/frame address changes the value.
                    provenance[dst] = i.MemoryIndex == Register.None && i.MemoryDisplacement64 == 0
                                      && i.MemoryBase != Register.None && i.MemoryBase != Register.RIP
                        ? ProvenanceOf(i.MemoryBase)
                        : "other";
                    break;
                }
                case Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor
                    when i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                         && BlockGraph.Normalize(i.Op0Register) == BlockGraph.Normalize(i.Op1Register):
                {
                    // Zeroing is a value change: only inert in a register nobody observes.
                    var dst = BlockGraph.Normalize(i.Op0Register);
                    if (ArgumentRegisters.Contains(dst) || CalleeSavedRegisters.Contains(dst) || dst == Register.RAX)
                        return false;
                    provenance[dst] = "other";
                    break;
                }
                case Mnemonic.Test or Mnemonic.Cmp:
                    // Flags only; no conditional branch may consume them (checked above), and the
                    // target does not receive flags as an argument.
                    if (i.Op0Kind == OpKind.Memory || i.Op1Kind == OpKind.Memory) return false;
                    break;
                case Mnemonic.Call or Mnemonic.Jmp
                    when i.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32:
                {
                    var t = i.NearBranchTarget;
                    if (t >= start && t < end) return false;   // internal jump: control flow we do not model
                    if (transferred) return false;
                    if (!IdentityPreserved(ArgumentRegisters)) return false;
                    if (i.Mnemonic == Mnemonic.Jmp && !IdentityPreserved(CalleeSavedRegisters)) return false;
                    transferred = true;
                    target = t;
                    if (i.Mnemonic == Mnemonic.Jmp) terminated = true;
                    else
                    {
                        // The call clobbers registers volatile on every supported ABI; RSI/RDI are
                        // callee-saved on one ABI and arguments on another, so their provenance is
                        // left for the restore check. The return value arrives in RAX/XMM0.
                        foreach (var r in ArgumentRegisters.Where(r => r is not (Register.RSI or Register.RDI)))
                            provenance[r] = "other";
                        provenance[Register.RAX] = "result";
                        provenance[Register.XMM0] = "result";
                    }
                    break;
                }
                case Mnemonic.Ret:
                    if (!transferred) return false;
                    if (!IdentityPreserved(CalleeSavedRegisters)) return false;
                    // The return registers must still hold the call's result, not a rewritten value.
                    if (ProvenanceOf(Register.RAX) != "result" || ProvenanceOf(Register.XMM0) != "result")
                        return false;
                    terminated = true;
                    break;
                default:
                    return false;
            }
        }
        return transferred && terminated;
    }

    /// <summary>Whether the memory operand is a plain frame slot ([rsp+disp] or [rbp+disp], no index),
    /// and its displacement. Any other memory access can observe or mutate state outside the frame.</summary>
    private static bool IsFrameMemory(in Instruction i, out long displacement)
    {
        displacement = unchecked((long)i.MemoryDisplacement64);
        return i.MemoryIndex == Register.None
               && BlockGraph.Normalize(i.MemoryBase) is Register.RSP or Register.RBP
               && i.MemorySegment == Register.None;
    }

    private enum W32ValKind { Unknown, FramePtr, ArgSlice, TempBufPtr, SretPtr, ReturnBufPtr }

    private readonly record struct W32Val(W32ValKind Kind, int Offset, int Width);

    /// <summary>
    /// Detects MSVC Win32 cdecl argument-forwarding wrappers that establish an <c>ebp</c> frame,
    /// copy incoming stack arguments verbatim to an outgoing call to <paramref name="target"/>
    /// (optionally via a temporary hidden struct-return buffer copied back into <c>[ebp+8]</c>),
    /// restore the frame, and return with zero other observable side effects.
    /// </summary>
    internal static bool IsWin32ForwardingWrapper(
        IReadOnlyList<Instruction> ins, ulong start, ulong end, out ulong target)
    {
        target = 0;
        if (ins.Count < 4) return false;
        var pos = 0;
        while (pos < ins.Count && ins[pos].Mnemonic == Mnemonic.Nop) pos++;
        if (pos + 2 >= ins.Count) return false;
        if (ins[pos] is not { Mnemonic: Mnemonic.Push, Op0Kind: OpKind.Register, Op0Register: Register.EBP })
            return false;
        if (ins[pos + 1] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op0Register: Register.EBP, Op1Kind: OpKind.Register, Op1Register: Register.ESP })
            return false;
        pos += 2;

        var gpr = new Dictionary<Register, W32Val>();
        var xmm = new Dictionary<Register, W32Val>();
        // Map of outgoing stack byte offset (measured from esp at the call site) to source incoming arg byte offset
        // (relative to ebp+8), or the temporary sret buffer pointer.
        var tempSretSize = 0;
        var sretCopiedBytes = new HashSet<int>();
        var espOff = 0; // relative to ebp (grows negative)
        var callEspOff = 0;
        var totalArgBytes = 0;
        var usesTempSret = false;
        var transferred = false;
        var terminated = false;

        // Track stack writes using ebp-relative offsets first, then rebase to espAtCall once we hit `call`.
        var ebpWriteBytes = new Dictionary<int, int>();
        var ebpWriteTempPtr = new HashSet<int>();

        void WriteStackSlice(int ebpDisp, W32Val val)
        {
            if (val.Kind == W32ValKind.ArgSlice)
            {
                for (var b = 0; b < val.Width; b++)
                    ebpWriteBytes[ebpDisp + b] = val.Offset + b;
            }
            else if (val.Kind == W32ValKind.TempBufPtr && val.Width == 4)
            {
                for (var b = 0; b < 4; b++)
                    ebpWriteTempPtr.Add(ebpDisp + b);
            }
        }

        int WidthOfMem(in Instruction i) => i.Mnemonic switch
        {
            Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa => 16,
            Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movlpd => 8,
            Mnemonic.Mov or Mnemonic.Movss or Mnemonic.Movd => 4,
            _ => 0,
        };

        bool IsIncomingArg(in Instruction i, out int argOff)
        {
            argOff = 0;
            if (i.MemoryBase != Register.EBP || i.MemoryIndex != Register.None || i.SegmentPrefix != Register.None)
                return false;
            var disp = unchecked((int)i.MemoryDisplacement32);
            if (disp < 8 || disp > 0x100) return false;
            argOff = disp - 8;
            return true;
        }

        bool IsLocalFramePtr(Register r, int disp, out int ebpDisp)
        {
            ebpDisp = 0;
            if (r == Register.ESP) { ebpDisp = espOff + disp; return true; }
            if (r == Register.EBP) { ebpDisp = disp; return true; }
            if (gpr.TryGetValue(BlockGraph.Normalize(r), out var v) && v.Kind == W32ValKind.FramePtr)
            {
                ebpDisp = v.Offset + disp;
                return true;
            }
            return false;
        }

        for (var idx = pos; idx < ins.Count; idx++)
        {
            var i = ins[idx];
            if (i.Mnemonic == Mnemonic.Int3)
            {
                if (!terminated) return false;
                continue;
            }
            if (terminated) return false;
            if (i.Mnemonic == Mnemonic.Nop) continue;
            if (i.FlowControl is FlowControl.ConditionalBranch or FlowControl.IndirectBranch or FlowControl.IndirectCall)
                return false;

            if (!transferred)
            {
                switch (i.Mnemonic)
                {
                    case Mnemonic.Sub when i.Op0Kind == OpKind.Register && i.Op0Register == Register.ESP
                        && i.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32:
                    {
                        var amt = unchecked((int)i.GetImmediate(1));
                        if (amt <= 0 || amt > 0x100 || (amt & 3) != 0) return false;
                        espOff -= amt;
                        break;
                    }
                    case Mnemonic.Push when i.Op0Kind == OpKind.Memory && IsIncomingArg(i, out var argOff):
                        espOff -= 4;
                        WriteStackSlice(espOff, new W32Val(W32ValKind.ArgSlice, argOff, 4));
                        break;
                    case Mnemonic.Push when i.Op0Kind == OpKind.Register
                        && gpr.TryGetValue(BlockGraph.Normalize(i.Op0Register), out var pv)
                        && pv.Kind is W32ValKind.ArgSlice or W32ValKind.TempBufPtr && pv.Width == 4:
                        espOff -= 4;
                        WriteStackSlice(espOff, pv);
                        break;
                    case Mnemonic.Lea when i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                        && i.MemoryBase == Register.EBP && i.MemoryIndex == Register.None:
                    {
                        var disp = unchecked((int)i.MemoryDisplacement32);
                        if (disp >= 0 || -disp > 64 || (-disp & 3) != 0 || espOff > disp) return false;
                        tempSretSize = -disp;
                        gpr[BlockGraph.Normalize(i.Op0Register)] = new W32Val(W32ValKind.TempBufPtr, disp, 4);
                        break;
                    }
                    case Mnemonic.Mov when i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                        && i.Op1Register == Register.ESP:
                        gpr[BlockGraph.Normalize(i.Op0Register)] = new W32Val(W32ValKind.FramePtr, espOff, 4);
                        break;
                    case Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa
                        or Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movd:
                    {
                        var w = WidthOfMem(i);
                        if (w == 0) return false;
                        var isXmm = i.Mnemonic is Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa
                            or Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movd;
                        var dict = isXmm ? xmm : gpr;
                        if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && IsIncomingArg(i, out var srcOff))
                        {
                            dict[BlockGraph.Normalize(i.Op0Register)] = new W32Val(W32ValKind.ArgSlice, srcOff, w);
                        }
                        else if (i.Op0Kind == OpKind.Memory && i.Op1Kind == OpKind.Register
                            && i.MemoryIndex == Register.None && i.SegmentPrefix == Register.None
                            && IsLocalFramePtr(i.MemoryBase, unchecked((int)i.MemoryDisplacement32), out var dstDisp)
                            && dstDisp < 0 && dstDisp >= espOff
                            && dict.TryGetValue(BlockGraph.Normalize(i.Op1Register), out var sv)
                            && sv.Kind == W32ValKind.ArgSlice && sv.Width == w)
                        {
                            WriteStackSlice(dstDisp, sv);
                        }
                        else return false;
                        break;
                    }
                    case Mnemonic.Call when i.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64:
                    {
                        var t = i.NearBranchTarget;
                        if (t >= start && t < end) return false;
                        callEspOff = espOff;
                        totalArgBytes = -espOff;
                        if (tempSretSize > 0)
                        {
                            // Case 2: hidden sret temp buffer at [ebp - tempSretSize]
                            totalArgBytes -= tempSretSize;
                            if (totalArgBytes < 8 || (totalArgBytes & 3) != 0) return false;
                            for (var b = 0; b < 4; b++)
                                if (!ebpWriteTempPtr.Contains(callEspOff + b)) return false;
                            for (var b = 4; b < totalArgBytes; b++)
                            {
                                if (!ebpWriteBytes.TryGetValue(callEspOff + b, out var src) || src != b)
                                    return false;
                            }
                            usesTempSret = true;
                            gpr.Clear();
                            xmm.Clear();
                            gpr[Register.RAX] = new W32Val(W32ValKind.ReturnBufPtr, 0, 4);
                        }
                        else
                        {
                            // Case 1: verbatim stack-arg forwarding
                            if (totalArgBytes <= 0 || totalArgBytes > 128 || (totalArgBytes & 3) != 0) return false;
                            for (var b = 0; b < totalArgBytes; b++)
                            {
                                if (!ebpWriteBytes.TryGetValue(callEspOff + b, out var src) || src != b)
                                    return false;
                            }
                        }
                        transferred = true;
                        target = t;
                        break;
                    }
                    default:
                        return false;
                }
            }
            else
            {
                switch (i.Mnemonic)
                {
                    case Mnemonic.Add when i.Op0Kind == OpKind.Register && i.Op0Register == Register.ESP
                        && i.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32:
                        espOff += unchecked((int)i.GetImmediate(1));
                        break;
                    case Mnemonic.Mov when i.Op0Kind == OpKind.Register && i.Op0Register == Register.ESP
                        && i.Op1Kind == OpKind.Register && i.Op1Register == Register.EBP:
                        espOff = 0;
                        break;
                    case Mnemonic.Mov when usesTempSret && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                        && IsIncomingArg(i, out var sretArgOff) && sretArgOff == 0:
                        gpr[BlockGraph.Normalize(i.Op0Register)] = new W32Val(W32ValKind.SretPtr, 0, 4);
                        break;
                    case Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa
                        or Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movd when usesTempSret:
                    {
                        var w = WidthOfMem(i);
                        if (w == 0) return false;
                        var isXmm = i.Mnemonic is Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa
                            or Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movd;
                        var dict = isXmm ? xmm : gpr;
                        if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                            && i.MemoryIndex == Register.None && i.SegmentPrefix == Register.None
                            && gpr.TryGetValue(BlockGraph.Normalize(i.MemoryBase), out var bv)
                            && bv.Kind == W32ValKind.ReturnBufPtr)
                        {
                            dict[BlockGraph.Normalize(i.Op0Register)] = new W32Val(W32ValKind.ReturnBufPtr, unchecked((int)i.MemoryDisplacement32), w);
                        }
                        else if (i.Op0Kind == OpKind.Memory && i.Op1Kind == OpKind.Register
                            && i.MemoryIndex == Register.None && i.SegmentPrefix == Register.None
                            && gpr.TryGetValue(BlockGraph.Normalize(i.MemoryBase), out var dv)
                            && dv.Kind == W32ValKind.SretPtr
                            && dict.TryGetValue(BlockGraph.Normalize(i.Op1Register), out var sv)
                            && sv.Kind == W32ValKind.ReturnBufPtr && sv.Width == w
                            && sv.Offset == unchecked((int)i.MemoryDisplacement32))
                        {
                            for (var b = 0; b < w; b++)
                                sretCopiedBytes.Add(sv.Offset + b);
                        }
                        else return false;
                        break;
                    }
                    case Mnemonic.Pop when i.Op0Kind == OpKind.Register && i.Op0Register == Register.EBP:
                        if (espOff != 0) return false;
                        if (usesTempSret)
                        {
                            for (var b = 0; b < tempSretSize; b++)
                                if (!sretCopiedBytes.Contains(b)) return false;
                        }
                        break;
                    case Mnemonic.Ret:
                        terminated = true;
                        break;
                    default:
                        return false;
                }
            }
        }
        return transferred && terminated;
    }
}
