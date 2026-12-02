using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Matches out-of-line <c>_inline</c> method copies where the C++ compiler inlined the method's single direct
/// non-helper callee <c>H</c> (e.g. <c>Mathf.RoundToInt</c> calling <c>bankers_round</c>, or
/// <c>Vector3.get_normalized</c> calling <c>Vector3.Normalize</c>). Expanding <c>H</c>'s global/call token stream
/// into the metadata method's token stream reproduces the inlined copy's exact token signature without PDBs.
/// </summary>
public static class InlinedCalleeMatcher
{
    public static IReadOnlyList<InlineCopyMatch> Match(
        NativeSymbolizer sym, X64Disassembler disasm, RuntimeHelperMap map, IReadOnlyList<ulong> unmatched)
    {
        if (unmatched.Count == 0) return [];
        var bySig = new Dictionary<string, List<(ulong Va, int Count)>>(StringComparer.Ordinal);
        foreach (var va in unmatched)
        {
            var fn = disasm.Disassemble(va, 0x2000);
            if (fn.Truncated || fn.Instructions.Count < 8) continue;
            var (tokens, convs) = Extract(fn, null);
            if (tokens.Count < 4) continue;
            var sig = Format(tokens, convs, EntryArgReadMask(fn));
            (bySig.TryGetValue(sig, out var list) ? list : bySig[sig] = []).Add((va, fn.Instructions.Count));
        }
        if (bySig.Count == 0) return [];

        var calleeCache = new ConcurrentDictionary<ulong, (List<string> Tokens, HashSet<Mnemonic> Convs)>();
        var matches = new ConcurrentBag<InlineCopyMatch>();
        Parallel.ForEach(sym.Map.Symbols.Values, s =>
        {
            var fn = disasm.Disassemble(s.Va, 0x400);
            if (fn.Truncated || fn.Instructions.Count is < 3 or > 60) return;
            var callees = NonHelperCallees(fn, map);
            if (callees.Count != 1) return;
            var h = callees[0];
            var hData = calleeCache.GetOrAdd(h, va => Extract(disasm.Disassemble(va, 0x2000), null));
            if (hData.Tokens.Count == 0) return;
            var (tokens, convs) = Extract(fn, (h, hData));
            if (tokens.Count < 4) return;
            if (bySig.TryGetValue(Format(tokens, convs, EntryArgReadMask(fn)), out var copies))
                foreach (var c in copies) matches.Add(new InlineCopyMatch(c.Va, s, c.Count));
        });
        return [.. matches.GroupBy(m => m.Va).Select(g => g
            .OrderBy(m => m.Original.MethodSpecIndex >= 0 ? 1 : 0)
            .ThenBy(m => m.Original.DisplayName.EndsWith("::.ctor", StringComparison.Ordinal) ? 1 : 0)
            .ThenBy(m => m.Original.DisplayName.Length)
            .First())];
    }

    private static List<ulong> NonHelperCallees(DisassembledFunction fn, RuntimeHelperMap map)
    {
        var list = new List<ulong>();
        foreach (var i in fn.Instructions)
        {
            if (i.Mnemonic == Mnemonic.Int3) break;
            if (i.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp) || i.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
            var t = i.NearBranchTarget;
            if (t >= fn.StartVa && t < fn.EndVa) continue;
            if (map.KindOf(t) != RuntimeHelperKind.Unknown) continue;
            if (map.ExportNames.TryGetValue(t, out var name) && CrtMath.IsKnown(name)) continue;
            if (!list.Contains(t)) list.Add(t);
        }
        return list;
    }

    private static (List<string> Tokens, HashSet<Mnemonic> Convs) Extract(
        DisassembledFunction fn, (ulong Callee, (List<string> Tokens, HashSet<Mnemonic> Convs) Data)? splice)
    {
        var tokens = new List<string>();
        var convs = new HashSet<Mnemonic>();
        foreach (var i in fn.Instructions)
        {
            if (i.Mnemonic == Mnemonic.Int3) break;
            if (i.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Cvtsd2ss or Mnemonic.Cvtps2pd or Mnemonic.Cvtpd2ps or Mnemonic.Cvttsd2si or Mnemonic.Cvttss2si or Mnemonic.Cvtsi2ss or Mnemonic.Cvtsi2sd)
                convs.Add(i.Mnemonic);
            for (var op = 0; op < i.OpCount; op++)
            {
                var k = i.GetOpKind(op);
                if (k == OpKind.Memory && i.IsIPRelativeMemoryOperand && i.MemorySize != MemorySize.UInt8)
                    tokens.Add($"M{i.IPRelativeMemoryAddress:X}");
                else if (k == OpKind.Memory && i.MemoryBase == Register.None && i.MemoryIndex == Register.None && i.MemoryDisplacement32 != 0 && i.MemorySize != MemorySize.UInt8)
                    tokens.Add($"M{i.MemoryDisplacement32:X}");
                else if (k is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16
                         && i.Mnemonic is Mnemonic.Call or Mnemonic.Jmp && (i.NearBranchTarget < fn.StartVa || i.NearBranchTarget >= fn.EndVa))
                {
                    if (splice is { } sp && i.NearBranchTarget == sp.Callee)
                    {
                        tokens.AddRange(sp.Data.Tokens);
                        convs.UnionWith(sp.Data.Convs);
                    }
                    else tokens.Add($"A{i.NearBranchTarget:X}");
                }
            }
        }
        return (tokens, convs);
    }

    private static uint EntryArgReadMask(DisassembledFunction fn)
    {
        var factory = new InstructionInfoFactory();
        uint readBeforeWrite = 0;
        uint written = 0;
        foreach (var ins in fn.Instructions)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            var zeroIdiom = ins.Mnemonic is Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor or Mnemonic.Xorpd
                && ins.OpCount == 2 && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register;
            var info = factory.GetInfo(ins);
            foreach (var u in info.GetUsedRegisters())
            {
                var bit = ArgRegBit(BlockGraph.Normalize(u.Register));
                if (bit == 0) continue;
                if (!zeroIdiom && u.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite
                    && (written & bit) == 0)
                    readBeforeWrite |= bit;
            }
            foreach (var u in info.GetUsedRegisters())
            {
                var bit = ArgRegBit(BlockGraph.Normalize(u.Register));
                if (bit != 0 && u.Access is OpAccess.Write or OpAccess.ReadWrite)
                    written |= bit;
            }
            if (ins.FlowControl == FlowControl.Call)
                written |= 0x3FFu;
        }
        return readBeforeWrite;
    }

    private static uint ArgRegBit(Register r) => r switch
    {
        Register.RCX => 1u << 0,
        Register.RDX => 1u << 1,
        Register.R8 => 1u << 2,
        Register.R9 => 1u << 3,
        Register.XMM0 => 1u << 4,
        Register.XMM1 => 1u << 5,
        Register.XMM2 => 1u << 6,
        Register.XMM3 => 1u << 7,
        Register.RDI => 1u << 8,
        Register.RSI => 1u << 9,
        _ => 0u,
    };

    private static string Format(List<string> tokens, HashSet<Mnemonic> convs, uint argMask) =>
        string.Join(',', tokens) + "|" + string.Join(',', convs.OrderBy(c => c)) + $"|A{argMask:X}";
}
