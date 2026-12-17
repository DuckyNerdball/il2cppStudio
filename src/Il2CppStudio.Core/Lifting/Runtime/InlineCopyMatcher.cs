using System.Collections.Concurrent;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>A non-metadata function proven identical to a metadata method body.</summary>
public sealed record InlineCopyMatch(ulong Va, NativeSymbol Original, int Instructions);

/// <summary>
/// Identifies out-of-line copies of managed methods (IL2CPP emits <c>Method_mXXXX_inline</c> functions into each
/// translation unit; MSVC keeps some out of line) by matching their normalized instruction stream against every
/// metadata method body. Only exact fingerprint matches are accepted, so a match is the same code, not a guess.
/// </summary>
public static class InlineCopyMatcher
{
    public static IReadOnlyList<InlineCopyMatch> Match(NativeSymbolizer sym, X64Disassembler disasm, IEnumerable<ulong> candidates, IDiagnosticSink sink, RuntimeHelperMap? map = null)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        var wanted = candidates.Distinct().ToList();
        if (wanted.Count == 0) return [];

        // Fingerprint the candidates first; only metadata bodies with a matching instruction count are fingerprinted.
        var candidatePrints = new ConcurrentDictionary<ulong, (string Print, int Count)>();
        Parallel.ForEach(wanted, va =>
        {
            var fn = disasm.Disassemble(va, 0x2000);
            var bodyCount = CountBodyInstructions(fn.Instructions);
            if (fn.Truncated || bodyCount < 3) return;
            candidatePrints[va] = (FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa), bodyCount);
        });
        var byPrint = candidatePrints.GroupBy(c => c.Value.Print).ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        var counts = candidatePrints.Values.Select(v => v.Count).ToHashSet();

        var matches = new ConcurrentBag<InlineCopyMatch>();
        var originals = sym.Map.Symbols.Values.Where(s => !candidatePrints.ContainsKey(s.Va)).ToList();
        Parallel.ForEach(originals, s =>
        {
            var fn = disasm.Disassemble(s.Va, 0x2000);
            var bodyCount = CountBodyInstructions(fn.Instructions);
            if (fn.Truncated || !counts.Contains(bodyCount)) return;
            var print = FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa);
            if (byPrint.TryGetValue(print, out var copies))
                foreach (var c in copies) matches.Add(new InlineCopyMatch(c, s, bodyCount));
        });

        // One original per copy (identical-code folding may give several equivalent originals: prefer non-generic).
        var result = matches.GroupBy(m => m.Va)
            .Select(g => ChooseOriginal(g))
            .OrderBy(m => m.Va)
            .ToList();
        if (map is not null)
        {
            var matchedVas = result.Select(m => m.Va).ToHashSet();
            var unmatched = wanted.Where(va => !matchedVas.Contains(va)).ToList();
            result.AddRange(InlinedCalleeMatcher.Match(sym, disasm, map, unmatched));
            var stillUnmatched = unmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(AdjustorThunkMatcher.Match(sym, disasm, stillUnmatched));
            stillUnmatched = stillUnmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(MatchForwardingWrappers(sym, disasm, stillUnmatched));
        }
        result.Sort((a, b) => a.Va.CompareTo(b.Va));
        var imageBase = sym.Registration.Reader.ImageBase;
        foreach (var m in result)
            sink.Debug(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
                $"sub_{m.Va - imageBase:X} is an out-of-line copy of {m.Original.DisplayName} ({m.Instructions} instructions, exact fingerprint match)",
                new() { Rva = m.Va - imageBase });
        sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
            $"Matched {result.Count} of {wanted.Count} non-metadata call targets to managed method bodies in {sw.Elapsed.TotalSeconds:F1}s.");
        return result;
    }

    internal static InlineCopyMatch ChooseOriginal(IEnumerable<InlineCopyMatch> matches) =>
        matches.OrderBy(m => m.Original.MethodSpecIndex >= 0 ? 1 : 0)
            .ThenBy(m => m.Original.DisplayName.Length)
            .ThenBy(m => m.Original.DisplayName, StringComparer.Ordinal)
            .ThenBy(m => m.Original.MethodIndex)
            .First();

    private static int CountBodyInstructions(IReadOnlyList<Iced.Intel.Instruction> ins)
    {
        var count = 0;
        foreach (var i in ins)
        {
            if (i.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            count++;
        }
        return count;
    }

    private static IReadOnlyList<InlineCopyMatch> MatchForwardingWrappers(
        NativeSymbolizer sym, X64Disassembler disasm, IReadOnlyList<ulong> unmatched)
    {
        var matches = new List<InlineCopyMatch>();
        foreach (var va in unmatched)
        {
            var fn = disasm.Disassemble(va, 0x200);
            if (fn.Truncated || fn.Instructions.Count is < 3 or > 25) continue;
            NativeSymbol? targetSym = null;
            var valid = true;
            foreach (var ins in fn.Instructions)
            {
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
                if (ins.FlowControl is Iced.Intel.FlowControl.ConditionalBranch or Iced.Intel.FlowControl.IndirectBranch or Iced.Intel.FlowControl.IndirectCall)
                { valid = false; break; }
                if (ins.FlowControl == Iced.Intel.FlowControl.UnconditionalBranch
                    && ins.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                    && ins.NearBranchTarget >= fn.StartVa && ins.NearBranchTarget < fn.EndVa)
                    continue;
                if (ins.Mnemonic is Iced.Intel.Mnemonic.Call or Iced.Intel.Mnemonic.Jmp)
                {
                    if (ins.Op0Kind is not (Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)) { valid = false; break; }
                    var s = sym.Map.SymbolAt(ins.NearBranchTarget);
                    if (s is null || targetSym is not null) { valid = false; break; }
                    targetSym = s;
                }
            }
            if (valid && targetSym is not null)
                matches.Add(new InlineCopyMatch(va, targetSym, fn.Instructions.Count));
        }
        return matches;
    }
}
