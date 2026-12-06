using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

/// <summary>
/// AAPCS32 (ARMv7 / Thumb-2) native method lifter using the pure-C# ARM32 decoder, lifting directly into
/// shared Unified IR expressions and CIL method bodies for Android armeabi-v7a.
/// </summary>
public sealed class Arm32Lifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, Arm32Disassembler disasm,
    IDiagnosticSink sink, Runtime.RuntimeHelperMap? helpers = null) : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);

    private sealed class Block(int start, ulong va)
    {
        public int Start { get; } = start;
        public int End { get; set; }
        public ulong Va { get; } = va;
        public CilInstructionLabel Label { get; } = new();
        public List<Block> Successors { get; } = [];
        public List<Block> Predecessors { get; } = [];
        public bool IsTrap { get; set; }
    }

    public LiftResult Lift(int methodIndex)
    {
        ArgumentLocations.Abi = NativeAbi.Win32;
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");

        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        try
        {
            var (start, end) = sym.Map.GetFunctionBounds(va, 0x4000);
            var code = sym.Registration.Reader.Slice(start, (int)Math.Min(end - start, 0x4000UL));
            var insns = disasm.DisassembleInstructions(code, start, out var isThumb, out var decodedBytes);
            insns = TrimLiteralPoolAfterReturn(insns, start, end);
            if (insns.Count == 0 && code.Length >= 2)
            {
                var off = Math.Min(decodedBytes, code.Length);
                var rawHex = Convert.ToHexString(code.Slice(off, Math.Min(8, code.Length - off)));
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                    $"ARMv7/Thumb decode stopped at RVA 0x{start + (ulong)off - sym.Registration.Reader.ImageBase:X} (offset +0x{off:X}): raw bytes [{rawHex}]",
                    loc(start + (ulong)off));
            }
            if (insns.Count == 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "empty function");

            var helperResolver = new HelperClassifier(sym.Registration.Reader, disasm);
            var (v16Usages, v16InitFlags) = md.Version.Major < 19
                ? ScanV16InitBlock(insns, isThumb, sym, helperResolver)
                : (new Dictionary<uint, MetadataUsage>(), new HashSet<uint>());

            var blocks = BuildBlocks(insns, sym);
            var elidedInsns = FindElidedNullChecks(insns, sym);
            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics) { Log = notes.Add };
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, pointerSize: 4);
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);

            var funcEnd = insns[^1].Address + (ulong)insns[^1].Size;
            var tr = new Translator(sym, stubs, stub.Module, method, shape, mem, body, helpers, helperResolver,
                v16Usages, v16InitFlags, isThumb, elidedInsns, notes, start, funcEnd);
            var order = TopologicalOrder(blocks);
            var emitted = order.ToHashSet();
            for (var bi = 0; bi < order.Count; bi++)
            {
                var b = order[bi];
                b.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                tr.EnterBlock(b, isEntry: b == blocks[0]);
                if (b.IsTrap)
                {
                    ctx.IL.Add(CilOpCodes.Ldnull);
                    ctx.IL.Add(CilOpCodes.Throw);
                    continue;
                }
                tr.TranslateBlock(ctx, insns, b, bi + 1 < order.Count ? order[bi + 1] : null, emitted);
            }

            if (body.Instructions.Count == 0 || body.Instructions[^1].OpCode.Code is not (CilCode.Ret or CilCode.Throw or CilCode.Br))
                tr.EmitDefaultReturn(ctx);

            body.Instructions.OptimizeMacros();
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);
            return new LiftResult(methodIndex, true, insns.Count, body.Instructions.Count, tr.Unsupported, tr.Unresolved, tr.Elided, null) { Notes = notes };
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"ARMv7 lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

    private static IReadOnlyList<Arm32Insn> TrimLiteralPoolAfterReturn(IReadOnlyList<Arm32Insn> insns, ulong funcStart, ulong funcEnd)
    {
        ulong maxBranchTarget = 0;
        var lastTerm = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (TryBranchTarget(ins, out _, out var target) && target >= funcStart && target < funcEnd && target > maxBranchTarget)
                maxBranchTarget = target;
            if ((IsReturn(ins) || (TryBranchTarget(ins, out var c, out var bt) && c is null && (bt < funcStart || bt >= funcEnd)))
                && ins.Address >= maxBranchTarget)
                lastTerm = i;
        }
        return lastTerm >= 0 && lastTerm + 1 < insns.Count ? [.. insns.Take(lastTerm + 1)] : insns;
    }

    private enum Arm32HelperKind { None, V16MethodInfo, V16TypeInfo, V16StringLiteral, NullCheck, ClassInit }

    private sealed class HelperClassifier
    {
        private readonly Binary.VirtualReader _reader;
        private readonly Arm32Disassembler _disasm;
        private readonly Dictionary<ulong, string> _exports = [];
        private readonly Dictionary<ulong, Arm32HelperKind> _cache = [];

        public HelperClassifier(Binary.VirtualReader reader, Arm32Disassembler disasm)
        {
            _reader = reader;
            _disasm = disasm;
            foreach (var (name, rva) in reader.Image.GetSymbols())
                _exports.TryAdd((reader.ImageBase + rva) & ~1UL, name);
        }

        public Arm32HelperKind Classify(ulong targetVa)
        {
            var cleanVa = targetVa & ~1UL;
            if (_cache.TryGetValue(cleanVa, out var cached)) return cached;
            var kind = ClassifyCore(cleanVa);
            _cache[cleanVa] = kind;
            return kind;
        }

        private Arm32HelperKind ClassifyCore(ulong va)
        {
            if (ClassifyName(ResolveSymbolName(va)) is not Arm32HelperKind.None and var direct)
                return direct;

            var mem = _reader.Slice(va, 64);
            if (mem.IsEmpty) return Arm32HelperKind.None;
            var insns = _disasm.DisassembleInstructions(mem, va, out _, out _);
            ulong singleCallee = 0;
            var callCount = 0;
            for (var i = 0; i < insns.Count && i < 20; i++)
            {
                var mn = insns[i].Mnemonic;
                if (mn is "bl" or "blx" or "b" && TryParseHexOrDec(insns[i].Operands, out var callee))
                {
                    singleCallee = callee & ~1UL;
                    callCount++;
                }
                if (IsReturn(insns[i]) && callCount > 0) break;
            }
            if (callCount == 1 && singleCallee != 0 && singleCallee != va)
                return ClassifyName(ResolveSymbolName(singleCallee));
            return Arm32HelperKind.None;
        }

        private string? ResolveSymbolName(ulong va)
        {
            if (_exports.TryGetValue(va, out var direct)) return direct;
            if (!_reader.IsMapped(va)) return null;
            // Decode classic ARM32 PLT entry: add ip, pc, #hi; add ip, ip, #mid; ldr pc, [ip, #lo]!
            var span = _reader.Slice(va, 12);
            if (span.Length < 12) return null;
            var w0 = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span);
            var w1 = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span[4..]);
            var w2 = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(span[8..]);
            if ((w0 & 0xFFFFF000u) == 0xE28FC000u && (w1 & 0xFFFFF000u) == 0xE28CC000u && (w2 & 0xFFFFF000u) == 0xE5BCF000u)
            {
                static uint Ror(uint imm8, uint rot) { var r = (int)(rot * 2); return r == 0 ? imm8 : (imm8 >> r) | (imm8 << (32 - r)); }
                var gotSlot = (uint)(va + 8) + Ror(w0 & 0xFFu, (w0 >> 8) & 0xFu) + Ror(w1 & 0xFFu, (w1 >> 8) & 0xFu) + (w2 & 0xFFFu);
                if (_reader.IsMapped(gotSlot))
                {
                    var resolved = _reader.ReadU32(gotSlot) & ~1UL;
                    if (_exports.TryGetValue(resolved, out var symName)) return symName;
                }
            }
            return null;
        }

        private static Arm32HelperKind ClassifyName(string? name)
        {
            if (string.IsNullOrEmpty(name)) return Arm32HelperKind.None;
            if (name.Contains("GetMethodInfoFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16MethodInfo;
            if (name.Contains("GetTypeInfoFromTypeIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16TypeInfo;
            if (name.Contains("GetStringLiteralFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16StringLiteral;
            if (name.Contains("RaiseNullReferenceException", StringComparison.Ordinal)) return Arm32HelperKind.NullCheck;
            if (name.Contains("ClassInit", StringComparison.Ordinal) || name.Contains("il2cpp_runtime_class_init", StringComparison.Ordinal)) return Arm32HelperKind.ClassInit;
            return Arm32HelperKind.None;
        }
    }

    private static (Dictionary<uint, MetadataUsage> Usages, HashSet<uint> InitFlags) ScanV16InitBlock(
        IReadOnlyList<Arm32Insn> insns, bool isThumb, NativeSymbolizer sym, HelperClassifier helpers)
    {
        var usages = new Dictionary<uint, MetadataUsage>();
        var flags = new HashSet<uint>();
        var rdr = sym.Registration.Reader;
        var regs = new Dictionary<string, (uint? Const, MetadataUsage? Usage)>(StringComparer.OrdinalIgnoreCase);
        var slots = new Dictionary<long, (uint? Const, MetadataUsage? Usage)>();
        var spDelta = 0L;

        ulong PcVal(ulong addr) => isThumb ? ((addr + 4) & ~3UL) : (addr + 8);

        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            var baseMnem = ins.Mnemonic;
            if (baseMnem.Length >= 5 && baseMnem is not ("ldrsb" or "ldrsh" or "vsqrt.f32" or "vadd.f32" or "vsub.f32" or "vmul.f32" or "vdiv.f32" or "vmla.f32" or "vmls.f32" or "vcmp.f32"))
            {
                var tail = baseMnem[^2..];
                if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl")
                    baseMnem = baseMnem[..^2];
            }
            if (baseMnem is "movs" or "adds" or "subs") baseMnem = baseMnem[..^1];

            if (baseMnem is "push" or "pop")
            {
                var delta = Math.Max(4, ins.Operands.Split(',').Length * 4);
                spDelta += baseMnem == "push" ? delta : -delta;
                continue;
            }
            if (baseMnem is "bl" or "blx")
            {
                if (Translator.TryParseImmPublic(ins.Operands, out var targetL))
                {
                    var kind = helpers.Classify(unchecked((ulong)targetL));
                    if (kind is Arm32HelperKind.V16MethodInfo or Arm32HelperKind.V16TypeInfo or Arm32HelperKind.V16StringLiteral
                        && regs.TryGetValue("r0", out var arg) && arg.Const is { } c)
                    {
                        MetadataUsage? u = kind switch
                        {
                            Arm32HelperKind.V16MethodInfo when sym.Registration.TryResolveV16EncodedMethodIndex(c, out var mk, out var tidx)
                                => new MetadataUsage(0, mk, tidx),
                            Arm32HelperKind.V16TypeInfo when (int)c >= 0 && (int)c < sym.Registration.TypeCount
                                => new MetadataUsage(0, MetadataUsageKind.TypeInfo, (int)c),
                            Arm32HelperKind.V16StringLiteral when (int)c >= 0 && (int)c < sym.Metadata.StringLiterals.Length
                                => new MetadataUsage(0, MetadataUsageKind.StringLiteral, (int)c),
                            _ => null,
                        };
                        regs["r0"] = (null, u);
                        continue;
                    }
                }
                regs.Remove("r0"); regs.Remove("r1"); regs.Remove("r2"); regs.Remove("r3"); regs.Remove("r12");
                continue;
            }

            var ops = Translator.SplitArgsPublic(ins.Operands);
            switch (baseMnem)
            {
                case "mov" or "movw" when ops.Length == 2:
                    if (ops[0] != "sp")
                    {
                        if (Translator.TryParseImmPublic(ops[1], out var imm))
                            regs[ops[0]] = (unchecked((uint)imm), null);
                        else if (regs.TryGetValue(ops[1], out var srcV))
                            regs[ops[0]] = srcV;
                        else
                            regs.Remove(ops[0]);
                    }
                    break;
                case "movt" when ops.Length == 2:
                    if (Translator.TryParseImmPublic(ops[1], out var hi))
                    {
                        var lo = regs.TryGetValue(ops[0], out var pv) && pv.Const is { } lc ? lc & 0xFFFFu : 0u;
                        regs[ops[0]] = ((unchecked((uint)hi) << 16) | lo, null);
                    }
                    break;
                case "add" when ops.Length == 3:
                    if (ops[0] == "sp" && ops[1] == "sp" && Translator.TryParseImmPublic(ops[2], out var adjAdd))
                        spDelta -= adjAdd;
                    else if (ops[1] == "pc" && regs.TryGetValue(ops[2], out var pcr) && pcr.Const is { } off)
                        regs[ops[0]] = (unchecked((uint)((long)PcVal(ins.Address) + unchecked((int)off))), null);
                    else if (regs.TryGetValue(ops[1], out var l) && l.Const is { } lc)
                    {
                        var rConst = Translator.TryParseImmPublic(ops[2], out var ri) ? unchecked((uint)ri)
                            : regs.TryGetValue(ops[2], out var rv) && rv.Const is { } rcv ? rcv : (uint?)null;
                        if (rConst is { } rc) regs[ops[0]] = (unchecked(lc + rc), null);
                        else regs.Remove(ops[0]);
                    }
                    else
                        regs.Remove(ops[0]);
                    break;
                case "sub" when ops.Length == 3:
                    if (ops[0] == "sp" && ops[1] == "sp" && Translator.TryParseImmPublic(ops[2], out var adjSub))
                        spDelta += adjSub;
                    else if (ops[0] != "sp")
                        regs.Remove(ops[0]);
                    break;
                case "ldr" or "ldrb" when ops.Length >= 2:
                {
                    Translator.ParseMemPublic(string.Join(", ", ops[1..]), out var bReg, out var iReg, out var disp);
                    if (bReg == "pc")
                    {
                        if (iReg is not null && regs.TryGetValue(iReg, out var ir) && ir.Const is { } iv) disp = unchecked((int)iv);
                        var targetVa = unchecked((uint)((long)PcVal(ins.Address) + disp));
                        regs[ops[0]] = rdr.IsMapped(targetVa) ? (rdr.ReadU32(targetVa), null) : (null, null);
                    }
                    else if (bReg == "sp")
                    {
                        regs[ops[0]] = slots.TryGetValue(disp - spDelta, out var sv) ? sv : (null, null);
                    }
                    else if (regs.TryGetValue(bReg, out var bv) && bv.Const is { } bAddr)
                    {
                        var idxVal = iReg is null ? 0u : (regs.TryGetValue(iReg, out var iv) && iv.Const is { } ic ? ic : 0u);
                        if (iReg is null || regs.GetValueOrDefault(iReg).Const is not null)
                        {
                            var addr = unchecked((uint)(bAddr + idxVal + disp));
                            regs[ops[0]] = rdr.IsMapped(addr) && baseMnem == "ldr" ? (rdr.ReadU32(addr), null) : (null, null);
                        }
                        else
                        {
                            regs.Remove(ops[0]);
                        }
                    }
                    else
                    {
                        regs.Remove(ops[0]);
                    }
                    break;
                }
                case "str" or "strb" when ops.Length >= 2:
                {
                    Translator.ParseMemPublic(string.Join(", ", ops[1..]), out var bReg, out var iReg, out var disp);
                    var val = regs.GetValueOrDefault(ops[0]);
                    if (bReg == "sp")
                    {
                        slots[disp - spDelta] = val;
                    }
                    else if (iReg is null && regs.TryGetValue(bReg, out var bv) && bv.Const is { } bAddr)
                    {
                        var addr = unchecked((uint)(bAddr + disp));
                        if (baseMnem == "str" && val.Usage is { } usage && rdr.IsWritableData(addr))
                            usages[addr] = usage;
                        else if (baseMnem == "strb" && val.Const == 1u && rdr.IsWritableData(addr))
                            flags.Add(addr);
                    }
                    break;
                }
            }
        }
        return (usages, flags);
    }

    private static bool IsArm32Terminator(Arm32Insn ins)
    {
        var m = ins.Mnemonic;
        return m is "b" or "bx" or "udf" or "bkpt"
            || (m.StartsWith("pop", StringComparison.Ordinal) || m.StartsWith("ldm", StringComparison.Ordinal) || m.StartsWith("ldr", StringComparison.Ordinal))
            && ins.Operands.Contains("pc", StringComparison.OrdinalIgnoreCase);
    }

    private static HashSet<int> FindElidedNullChecks(IReadOnlyList<Arm32Insn> insns, NativeSymbolizer sym)
    {
        var elided = new HashSet<int>();
        for (var i = 0; i + 2 < insns.Count; i++)
        {
            if (TryBranchTarget(insns[i], out var cond, out var target) && cond is not null
                && insns[i + 1].Mnemonic.StartsWith("bl", StringComparison.Ordinal)
                && TryParseHexOrDec(insns[i + 1].Operands, out var blTarget)
                && sym.Map.SymbolAt(blTarget) is null
                && target == insns[i + 2].Address)
            {
                elided.Add(i);
                elided.Add(i + 1);
            }
        }
        return elided;
    }

    private static List<Block> BuildBlocks(IReadOnlyList<Arm32Insn> insns, NativeSymbolizer sym)
    {
        var idxAt = new Dictionary<ulong, int>(insns.Count);
        for (var i = 0; i < insns.Count; i++) idxAt[insns[i].Address] = i;

        bool IsNullCheckSkip(int i) =>
            i + 2 < insns.Count
            && TryBranchTarget(insns[i], out var c, out var t) && c is not null
            && insns[i + 1].Mnemonic.StartsWith("bl", StringComparison.Ordinal)
            && TryParseHexOrDec(insns[i + 1].Operands, out var blTarget)
            && sym.Map.SymbolAt(blTarget) is null
            && t == insns[i + 2].Address;

        bool IsTrapAt(ulong target)
        {
            if (!idxAt.TryGetValue(target, out var i)) return false;
            var hasBl = false;
            for (var k = i; k < Math.Min(insns.Count, i + 3); k++)
            {
                var mn = insns[k].Mnemonic;
                if (mn == "bx" || (mn == "pop" && insns[k].Operands.Contains("pc"))) return false;
                if (mn.StartsWith("bl", StringComparison.Ordinal))
                {
                    if (TryParseHexOrDec(insns[k].Operands, out var bt) && sym.Map.SymbolAt(bt) is not null) return false;
                    hasBl = true;
                    continue;
                }
                if (hasBl && mn == "b") return false;
            }
            return hasBl && i >= insns.Count - 3;
        }

        var leaders = new SortedSet<int> { 0 };
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (IsReturn(ins)) { if (i + 1 < insns.Count) leaders.Add(i + 1); continue; }
            if (IsNullCheckSkip(i)) { i++; continue; }
            if (TryBranchTarget(ins, out var cond, out var target))
            {
                if (cond is null)
                {
                    if (idxAt.TryGetValue(target, out var ti)) leaders.Add(ti);
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                }
                else if (!IsTrapAt(target) && idxAt.TryGetValue(target, out var ci))
                {
                    leaders.Add(ci);
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                }
            }
        }

        var list = leaders.ToList();
        var blocks = new List<Block>(list.Count);
        var byVa = new Dictionary<ulong, Block>(list.Count);
        for (var n = 0; n < list.Count; n++)
        {
            var b = new Block(list[n], insns[list[n]].Address) { End = n + 1 < list.Count ? list[n + 1] : insns.Count };
            blocks.Add(b);
            byVa[b.Va] = b;
        }

        for (var bi = 0; bi < blocks.Count; bi++)
        {
            var b = blocks[bi];
            if (b.End - b.Start <= 2 && IsTrapAt(b.Va) && b != blocks[0]) { b.IsTrap = true; continue; }
            var last = insns[b.End - 1];
            if (IsReturn(last)) continue;
            if (TryBranchTarget(last, out var cond, out var target))
            {
                if (cond is null)
                {
                    if (byVa.TryGetValue(target, out var tb) && !tb.IsTrap) b.Successors.Add(tb);
                    continue;
                }
                if (byVa.TryGetValue(target, out var cb) && !cb.IsTrap && !IsTrapAt(target)) b.Successors.Add(cb);
                if (bi + 1 < blocks.Count && !blocks[bi + 1].IsTrap) b.Successors.Add(blocks[bi + 1]);
                continue;
            }
            if (bi + 1 < blocks.Count && !blocks[bi + 1].IsTrap) b.Successors.Add(blocks[bi + 1]);
        }

        foreach (var b in blocks)
            foreach (var s in b.Successors.Distinct())
                s.Predecessors.Add(b);
        return blocks;
    }

    private static List<Block> TopologicalOrder(List<Block> blocks)
    {
        var seen = new HashSet<Block>();
        var q = new Queue<Block>();
        seen.Add(blocks[0]);
        q.Enqueue(blocks[0]);
        while (q.Count > 0)
        {
            var c = q.Dequeue();
            foreach (var s in c.Successors) if (!s.IsTrap && seen.Add(s)) q.Enqueue(s);
        }
        return [.. blocks.Where(seen.Contains)];
    }

    private static bool IsReturn(in Arm32Insn ins) =>
        ins.Mnemonic == "bx" && ins.Operands.Trim() == "lr"
        || ins.Mnemonic == "pop" && ins.Operands.Contains("pc");

    private static bool TryBranchTarget(in Arm32Insn ins, out string? cond, out ulong target)
    {
        cond = null; target = 0;
        var m = ins.Mnemonic;
        if (m is "cbz" or "cbnz")
        {
            cond = m;
            var comma = ins.Operands.LastIndexOf(',');
            return comma > 0 && TryParseHexOrDec(ins.Operands.AsSpan(comma + 1), out target);
        }
        if (m == "b") return TryParseHexOrDec(ins.Operands, out target);
        if (m.Length == 3 && m[0] == 'b' && !m.StartsWith("bl", StringComparison.Ordinal) && m != "bic" && m != "bics" && m != "bfc" && m != "bfi" && m != "bkpt" && m != "bx" && m != "blx")
        {
            cond = m[1..];
            return TryParseHexOrDec(ins.Operands, out target);
        }
        return false;
    }

    private static bool TryParseHexOrDec(ReadOnlySpan<char> span, out ulong value)
    {
        span = span.Trim();
        if (span.StartsWith("#")) span = span[1..].Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            return ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out value);
        return ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }

    private sealed class Translator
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
        private readonly HelperClassifier _classifier;
        private readonly Dictionary<uint, MetadataUsage> _v16Usages;
        private readonly HashSet<uint> _v16InitFlags;
        private readonly bool _isThumb;
        private readonly HashSet<int> _elided;
        private readonly List<string> _notes;
        private readonly ulong _funcStart, _funcEnd;
        private readonly Dictionary<string, Expr> _regs = new(StringComparer.OrdinalIgnoreCase);
        private readonly Dictionary<long, Expr> _slots = [];
        private readonly Dictionary<string, CilLocalVariable> _spill = new(StringComparer.OrdinalIgnoreCase);
        private readonly Dictionary<Block, Dictionary<string, Expr>> _exit = [];
        private readonly Dictionary<Block, (EmitContext Ctx, CilInstruction? Anchor)> _exitAnchors = [];
        private readonly Dictionary<Block, Dictionary<string, CilLocalVariable>> _entryLocals = [];
        private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<(int TypeDef, long Offset)> _writtenStructSlice = [];
        private CilLocalVariable? _retBuf;
        private long _spDelta;
        private bool _flagsFloat;
        private Expr? _flagL, _flagR;

        public int Unsupported { get; private set; }
        public int Unresolved { get; private set; }
        public int Elided { get; private set; }

        public Translator(NativeSymbolizer sym, StubAssemblyBuilder stubs, ModuleDefinition module, MethodDefinition method,
            MethodShape shape, MemoryResolver mem, CilMethodBody body, Runtime.RuntimeHelperMap? helpers, HelperClassifier classifier,
            Dictionary<uint, MetadataUsage> v16Usages, HashSet<uint> v16InitFlags,
            bool isThumb, HashSet<int> elided, List<string> notes, ulong funcStart, ulong funcEnd)
        {
            _sym = sym; _stubs = stubs; _module = module; _method = method; _shape = shape;
            _mem = mem; _body = body; _f = module.CorLibTypeFactory; _helpers = helpers; _classifier = classifier;
            _v16Usages = v16Usages; _v16InitFlags = v16InitFlags;
            _isThumb = isThumb; _elided = elided; _notes = notes; _funcStart = funcStart; _funcEnd = funcEnd;
        }

        public static bool TryParseImmPublic(string text, out long val) => TryParseImm(text, out val);
        public static string[] SplitArgsPublic(string ops) => SplitArgs(ops);
        public static void ParseMemPublic(string memStr, out string baseReg, out string? indexReg, out long disp) =>
            ParseMem(memStr, out baseReg, out indexReg, out disp);

        private CilLocalVariable NewLocal(TypeSignature t) { var l = new CilLocalVariable(t); _body.LocalVariables.Add(l); return l; }

        public void EnterBlock(Block b, bool isEntry)
        {
            if (isEntry)
            {
                _regs.Clear();
                var rIdx = 0;
                if (_shape.HasReturnBuffer)
                {
                    _retBuf = NewLocal(_shape.ReturnType);
                    _regs[$"r{rIdx++}"] = new AddressExpr(new LocalExpr(_retBuf));
                }
                if (!_shape.IsStatic)
                {
                    var declType = _method.DeclaringType!.ToTypeSignature(_shape.DeclaringIsValueType);
                    _regs[$"r{rIdx++}"] = _shape.DeclaringIsValueType
                        ? new AddressExpr(new ThisStructExpr(declType))
                        : new ArgExpr(_method.Parameters.ThisParameter!, declType);
                }
                for (var p = 0; p < _shape.Parameters.Count && p < _method.Parameters.Count; p++)
                {
                    var pt = _shape.Parameters[p];
                    var arg = new ArgExpr(_method.Parameters[p], pt);
                    var key = rIdx < 4 ? $"r{rIdx}" : $"stack_{rIdx}";
                    _regs[key] = Expr.KindOf(pt) == ValueKind.Struct && _mem.ValueSize(pt) > 4 ? new AddressExpr(arg) : arg;
                    rIdx += Expr.KindOf(pt) is ValueKind.I8 or ValueKind.R8 ? 2 : 1;
                }
                if (rIdx < 4) _regs[$"r{rIdx}"] = new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method");
                return;
            }
            var donePreds = b.Predecessors.Where(_exit.ContainsKey).ToList();
            if (donePreds.Count == 0) return;
            _regs.Clear();
            if (donePreds.Count == 1)
            {
                foreach (var kv in _exit[donePreds[0]]) _regs[kv.Key] = kv.Value;
                return;
            }
            var commonKeys = _exit[donePreds[0]].Keys.Where(k => donePreds.All(p => _exit[p].ContainsKey(k))).ToList();
            foreach (var r in commonKeys)
            {
                var vals = donePreds.Select(p => _exit[p][r]).ToList();
                var first = vals[0];
                if (vals.All(v => SameValue(v, first)))
                {
                    _regs[r] = first;
                    continue;
                }
                if (vals.All(v => v is LocalExpr) && vals.Cast<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var sameLocal])
                {
                    _regs[r] = new LocalExpr(sameLocal);
                    (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m0) ? m0 : [])[r] = sameLocal;
                    continue;
                }
                var phiType = JoinPhiHelpers.ChooseSlotPhiType(vals, _f, _mem)
                    ?? first.Type
                    ?? (first.Kind == ValueKind.R4 ? _f.Single : first.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                var phiLocal = NewLocal(phiType);
                (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m) ? m : [])[r] = phiLocal;
                foreach (var p in donePreds)
                {
                    var val = _exit[p][r];
                    if (val is LocalExpr le && le.Local == phiLocal) continue;
                    if (_exitAnchors.TryGetValue(p, out var exitInfo))
                        SpliceArm32PhiStore(exitInfo.Ctx, p, val, phiLocal);
                }
                _regs[r] = new LocalExpr(phiLocal);
            }
        }

        public void TranslateBlock(EmitContext ctx, IReadOnlyList<Arm32Insn> insns, Block b, Block? nextInEmit, HashSet<Block> emitted)
        {
            for (var i = b.Start; i < b.End; i++)
            {
                if (_elided.Contains(i)) { Elided++; continue; }
                var ins = insns[i];
                if (IsReturn(ins))
                {
                    EmitReturn(ctx);
                    return;
                }
                if (TryBranchTarget(ins, out var cond, out var target))
                {
                    if (cond is null)
                    {
                        if (target < _funcStart || target >= _funcEnd) { EmitCallTarget(ctx, target); EmitReturn(ctx); return; }
                        SpillOut(ctx, b);
                        if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
                            ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
                        return;
                    }
                    var targetBlock = b.Successors.FirstOrDefault(s => s.Va == target && emitted.Contains(s));
                    var ft = b.Successors.FirstOrDefault(s => s != targetBlock && emitted.Contains(s)) ?? (b.Successors.Count > 1 && emitted.Contains(b.Successors[1]) ? b.Successors[1] : null);
                    if (targetBlock is null)
                    {
                        Elided++;
                        continue;
                    }
                    var cmpExpr = BuildBranchCondition(ins, cond);
                    SpillOut(ctx, b);
                    if (cmpExpr is MarkerExpr { Marker: MarkerKind.InitFlag } mf)
                    {
                        Elided++;
                        if (mf.Describe() == "cctor_guard")
                        {
                            if (targetBlock != nextInEmit) ctx.IL.Add(CilOpCodes.Br, targetBlock.Label);
                        }
                        else
                        {
                            if (cond == "ne" && targetBlock != nextInEmit) ctx.IL.Add(CilOpCodes.Br, targetBlock.Label);
                            else if (ft is not null && ft != nextInEmit) ctx.IL.Add(CilOpCodes.Br, ft.Label);
                        }
                        return;
                    }
                    cmpExpr.Emit(ctx);
                    ctx.IL.Add(CilOpCodes.Brtrue, targetBlock.Label);
                    if (ft is not null && ft != nextInEmit) ctx.IL.Add(CilOpCodes.Br, ft.Label);
                    return;
                }
                TranslateOne(ctx, ins);
            }
            SpillOut(ctx, b);
            if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
                ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
        }

        private void TranslateOne(EmitContext ctx, in Arm32Insn ins)
        {
            var m = ins.Mnemonic;
            if (m is "push" or "vpush" or "pop" or "vpop" or "nop")
            {
                var delta = Math.Max(4, (ins.Operands.Split(',').Length) * (m.StartsWith('v') ? 8 : 4));
                _spDelta += m.EndsWith("push") ? delta : m.EndsWith("pop") ? -delta : 0;
                return;
            }
            if (m is "bl" or "blx")
            {
                if (TryParseHexOrDec(ins.Operands, out var target))
                    EmitCallTarget(ctx, target);
                else if (_regs.TryGetValue(ins.Operands.Trim(), out var targetExpr) && targetExpr is ConstExpr tc && tc.Value != 0)
                    EmitCallTarget(ctx, unchecked((uint)tc.Value));
                else
                {
                    Unresolved++;
                    ctx.IL.Add(CilOpCodes.Ldstr, $"arm32_indirect@{ins.Address:X}");
                    Emit4Args(ctx);
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                    _regs["r0"] = StoreI64ToI32(ctx);
                }
                return;
            }
            if (m == "vmrs") return;

            // Handle conditional instruction suffixes (e.g. moveq, movne, ldrne, strne) and Thumb flag-setting 's'
            var baseMnem = StripConditionSuffix(m, out var condSuffix);
            if (baseMnem is "movs" or "adds" or "subs" or "muls" or "ands" or "orrs" or "eors" or "lsls" or "lsrs" or "asrs")
                baseMnem = baseMnem[..^1];
            CilInstructionLabel? skipCond = null;
            if (condSuffix is not null && BuildBranchCondition(ins, condSuffix) is { } condExpr)
            {
                if (baseMnem == "mov")
                {
                    var parts = SplitArgs(ins.Operands);
                    if (parts.Length == 2)
                    {
                        var dst = parts[0];
                        var cur = _regs.TryGetValue(dst, out var existing) ? existing : new ConstExpr(0, ValueKind.I4);
                        var newVal = ReadOperand(ins, parts[1], preferFloat: false);
                        var t = newVal.Type ?? cur.Type ?? _f.Int32;
                        var l = NewLocal(t);
                        var elseLbl = new CilInstructionLabel();
                        var endLbl = new CilInstructionLabel();
                        condExpr.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Brfalse, elseLbl);
                        Expr.EmitAs(ctx, newVal, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        ctx.IL.Add(CilOpCodes.Br, endLbl);
                        elseLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        Expr.EmitAs(ctx, cur, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        endLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        _regs[dst] = new LocalExpr(l);
                        return;
                    }
                }
                skipCond = new CilInstructionLabel();
                condExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Brfalse, skipCond);
            }

            var ops = SplitArgs(ins.Operands);
            switch (baseMnem)
            {
                case "mov" or "movw" when ops.Length == 2:
                    if (ops[0] == "sp")
                    {
                        if (ReadReg(ops[1]) is StackAddrPlaceholder sp) _spDelta = -sp.Key;
                    }
                    else if (ops[1] == "sp")
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(-_spDelta);
                    }
                    else
                    {
                        _regs[ops[0]] = ReadOperand(ins, ops[1], preferFloat: false);
                    }
                    break;
                case "movt" when ops.Length == 2:
                    if (TryParseImm(ops[1], out var hi16))
                    {
                        var lo16 = _regs.TryGetValue(ops[0], out var prev) && prev is ConstExpr lc ? (uint)lc.Value & 0xFFFFu : 0u;
                        _regs[ops[0]] = new ConstExpr(unchecked((int)(((uint)hi16 << 16) | lo16)), ValueKind.I4);
                    }
                    break;
                case "vmov" or "vmov.f32" or "vmov.f64" when ops.Length == 2:
                {
                    var val = ReadOperand(ins, ops[1], preferFloat: true);
                    if (ops[0].StartsWith('s') && val is ConstExpr cBits)
                        val = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cBits.Value)), true);
                    _regs[ops[0]] = val;
                    break;
                }
                case "add" when ops.Length == 3:
                {
                    if (ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta -= adj; break; }
                    if (ops[1] == "pc")
                    {
                        var off = ReadOperand(ins, ops[2], false) is ConstExpr c ? c.Value : 0;
                        var targetVa = unchecked((uint)((long)PcVal(ins.Address) + off));
                        if (_sym.TryGetUsage(targetVa, out var u)) _regs[ops[0]] = UsageValue(u);
                        else _regs[ops[0]] = new ConstExpr(targetVa, ValueKind.I4);
                        break;
                    }
                    if (ops[1] == "sp" && TryParseImm(ops[2], out var spOff))
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(spOff - _spDelta);
                        break;
                    }
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ReadOperand(ins, ops[2], false);
                    if (l is ConstExpr lc && r is ConstExpr rcAdd) _regs[ops[0]] = new ConstExpr(unchecked(lc.Value + rcAdd.Value), ValueKind.I4);
                    else if (l is StackAddrPlaceholder lsp && r is ConstExpr rcSp) _regs[ops[0]] = new StackAddrPlaceholder(lsp.Key + rcSp.Value);
                    else if (r is ConstExpr rc && _mem.ResolveFieldAddress(l, rc.Value) is { } fa) _regs[ops[0]] = fa;
                    else _regs[ops[0]] = new BinaryExpr(CilOpCodes.Add, l, r, ValueKind.I4);
                    break;
                }
                case "sub" when ops.Length == 3:
                {
                    if (ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta += adj; break; }
                    if (ops[0] == "sp" && ReadOperand(ins, ops[1], false) is StackAddrPlaceholder sp && TryParseImm(ops[2], out var spAdj))
                    {
                        _spDelta = -(sp.Key - spAdj);
                        break;
                    }
                    var sl = ReadOperand(ins, ops[1], false);
                    var sr = ReadOperand(ins, ops[2], false);
                    if (sl is ConstExpr slc && sr is ConstExpr src) _regs[ops[0]] = new ConstExpr(unchecked(slc.Value - src.Value), ValueKind.I4);
                    else if (sl is StackAddrPlaceholder ssp && sr is ConstExpr sRc) _regs[ops[0]] = new StackAddrPlaceholder(ssp.Key - sRc.Value);
                    else _regs[ops[0]] = new BinaryExpr(CilOpCodes.Sub, sl, sr, ValueKind.I4);
                    break;
                }
                case "sxtb" or "uxtb" or "sxth" or "uxth" when ops.Length == 2:
                    _regs[ops[0]] = ReadOperand(ins, ops[1], false);
                    break;
                case "mul" or "and" or "orr" or "eor" or "lsl" or "lsr" or "asr" when ops.Length == 3:
                {
                    var al = ReadOperand(ins, ops[1], false);
                    var ar = ReadOperand(ins, ops[2], false);
                    if (baseMnem == "and" && ar is ConstExpr { Value: 1 } && (al is MarkerExpr { Marker: MarkerKind.InitFlag } || al.Type?.FullName == "System.Boolean"))
                    {
                        _regs[ops[0]] = al;
                        break;
                    }
                    var cil = baseMnem switch
                    {
                        "mul" => CilOpCodes.Mul, "and" => CilOpCodes.And, "orr" => CilOpCodes.Or, "eor" => CilOpCodes.Xor,
                        "lsl" => CilOpCodes.Shl, "asr" => CilOpCodes.Shr, _ => CilOpCodes.Shr_Un,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, al, ar, ValueKind.I4);
                    break;
                }
                case "vadd.f32" or "vsub.f32" or "vmul.f32" or "vdiv.f32" when ops.Length == 3:
                {
                    var cil = baseMnem switch
                    {
                        "vadd.f32" => CilOpCodes.Add, "vsub.f32" => CilOpCodes.Sub,
                        "vmul.f32" => CilOpCodes.Mul, _ => CilOpCodes.Div,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, ReadOperand(ins, ops[1], true), ReadOperand(ins, ops[2], true), ValueKind.R4);
                    break;
                }
                case "vmla.f32" or "vmls.f32" when ops.Length == 3:
                {
                    var d = ReadOperand(ins, ops[0], true);
                    var n = ReadOperand(ins, ops[1], true);
                    var m2 = ReadOperand(ins, ops[2], true);
                    var prod = new BinaryExpr(CilOpCodes.Mul, n, m2, ValueKind.R4);
                    _regs[ops[0]] = new BinaryExpr(baseMnem == "vmla.f32" ? CilOpCodes.Add : CilOpCodes.Sub, d, prod, ValueKind.R4);
                    break;
                }
                case "cmp" when ops.Length == 2:
                    _flagsFloat = false;
                    _flagL = ReadOperand(ins, ops[0], false);
                    _flagR = ReadOperand(ins, ops[1], false);
                    break;
                case "tst" when ops.Length == 2:
                {
                    _flagsFloat = false;
                    var tl = ReadOperand(ins, ops[0], false);
                    var tr = ReadOperand(ins, ops[1], false);
                    if (tr is ConstExpr { Value: 1 } && (tl is MarkerExpr { Marker: MarkerKind.InitFlag } || tl.Type?.FullName == "System.Boolean"
                        || tl is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr { Value: 1 } }))
                    {
                        _flagL = tl;
                        _flagR = new ConstExpr(0, ValueKind.I4);
                    }
                    else
                    {
                        _flagL = new BinaryExpr(CilOpCodes.And, tl, tr, ValueKind.I4);
                        _flagR = new ConstExpr(0, ValueKind.I4);
                    }
                    break;
                }
                case "vcmp.f32" when ops.Length == 2:
                    _flagsFloat = true;
                    _flagL = ReadOperand(ins, ops[0], true);
                    _flagR = ReadOperand(ins, ops[1], true);
                    break;
                case "vld1.32" or "vld1.64" or "vld1.8" when ops.Length >= 2:
                {
                    var firstD = ops[0].Trim('{', '}', ' ').Split(',')[0].Trim();
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is AddressExpr ae && disp == 0)
                        _regs[firstD] = ae.Target;
                    else if (bExpr is StackAddrPlaceholder sp && _slots.TryGetValue(sp.Key + disp, out var sv))
                        _regs[firstD] = sv;
                    break;
                }
                case "vst1.32" or "vst1.64" or "vst1.8" when ops.Length >= 2:
                {
                    var firstD = ops[0].Trim('{', '}', ' ').Split(',')[0].Trim();
                    var srcVal = ReadReg(firstD);
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is StackAddrPlaceholder sp)
                        _slots[sp.Key + disp] = srcVal;
                    break;
                }
                case "vldmia" or "vldm" or "vstmia" or "vstm" when ops.Length >= 2:
                {
                    var baseToken = ops[0].TrimEnd('!');
                    var baseExpr = ReadReg(baseToken);
                    var regList = ExpandVfpRegList(string.Join(", ", ops[1..]));
                    var isLoad = baseMnem.StartsWith("vld", StringComparison.Ordinal);
                    for (var ri = 0; ri < regList.Count; ri++)
                    {
                        var off = ri * 4L;
                        var isF = regList[ri].StartsWith('s');
                        var sz = isF ? 4 : 8;
                        if (isLoad)
                        {
                            _regs[regList[ri]] = baseExpr is StackAddrPlaceholder sp
                                ? (_slots.GetValueOrDefault(sp.Key + off) ?? new NativeExpr($"stack[0x{sp.Key + off:X}]", isF ? ValueKind.R4 : ValueKind.R8))
                                : (_mem.Load(baseExpr, null, 1, off, sz) ?? new NativeExpr($"*({baseExpr.Describe()}+0x{off:X})", isF ? ValueKind.R4 : ValueKind.R8));
                        }
                        else
                        {
                            var val = ReadReg(regList[ri]);
                            if (baseExpr is StackAddrPlaceholder sp) _slots[sp.Key + off] = val;
                            else _mem.Store(ctx, baseExpr, null, 1, off, sz, val);
                        }
                    }
                    break;
                }
                case "ldr" or "ldrb" or "ldrh" or "ldrsh" or "ldrsb" or "vldr" when ops.Length >= 2:
                {
                    var dst = ops[0];
                    var size = baseMnem is "ldrb" or "ldrsb" ? 1 : baseMnem is "ldrh" or "ldrsh" ? 2 : 4;
                    var isF = baseMnem == "vldr" || dst.StartsWith('s');
                    var memStr = string.Join(", ", ops[1..]);
                    _regs[dst] = LoadMemory(ins.Address, memStr, size, isF);
                    break;
                }
                case "str" or "strb" or "strh" or "vstr" when ops.Length >= 2:
                {
                    var isF = baseMnem == "vstr" || ops[0].StartsWith('s');
                    var size = baseMnem == "strb" ? 1 : baseMnem == "strh" ? 2 : 4;
                    var memStr = string.Join(", ", ops[1..]);
                    StoreMemory(ctx, ins, memStr, size, ReadOperand(ins, ops[0], isF));
                    break;
                }
                default:
                    Unsupported++;
                    _notes.Add($"unsupported instruction at 0x{ins.Address - _sym.Registration.Reader.ImageBase:X}: {m} {ins.Operands}");
                    break;
            }

            if (skipCond is not null) skipCond.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }

        private Expr LoadMemory(ulong pc, string memStr, int size, bool isF)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "pc")
            {
                var pcVal = PcVal(pc);
                if (idxReg is not null && ReadReg(idxReg) is ConstExpr cOff) disp = cOff.Value;
                var targetVa = unchecked((uint)((long)pcVal + disp));
                if (_sym.TryGetUsage(targetVa, out var u)) return UsageValue(u);
                var rdr = _sym.Registration.Reader;
                var val = rdr.IsMapped(targetVa) ? rdr.ReadU32(targetVa) : 0;
                if (idxReg is null && _sym.TryGetUsage(val, out var u2)) return UsageValue(u2);
                if (idxReg is not null && rdr.IsWritableData(targetVa) && _sym.TryGetUsage(val, out var gu)) { var ge = UsageValue(gu); _gotValues.Add(ge); return ge; }
                return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
            }
            if (baseReg == "sp")
            {
                var key = disp - _spDelta;
                return _slots.GetValueOrDefault(key) ?? new NativeExpr($"stack[0x{key:X}]", isF ? ValueKind.R4 : ValueKind.I4);
            }
            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr cb)
            {
                var idxConst = idxReg is null ? 0L : (ReadReg(idxReg) is ConstExpr ic ? ic.Value : long.MinValue);
                if (idxConst != long.MinValue)
                {
                    var addr = unchecked((uint)(cb.Value + idxConst + disp));
                    if (_v16InitFlags.Contains(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, "init_flag");
                    if (idxReg is null && disp == 0 && _v16Usages.TryGetValue(addr, out var lu)) return UsageValue(lu);
                    if (_sym.TryGetUsage(addr, out var u)) return UsageValue(u);
                    var rdr = _sym.Registration.Reader;
                    if (idxReg is not null && size == 4 && rdr.IsMapped(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_sym.TryGetUsage(val, out var gu)) { var ge = UsageValue(gu); _gotValues.Add(ge); return ge; }
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (idxReg is null && disp == 0 && size == 4 && rdr.IsMapped(addr) && !rdr.IsWritableData(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_v16Usages.TryGetValue(val, out var vlu)) return UsageValue(vlu);
                        if (_sym.TryGetUsage(val, out var vsu)) return UsageValue(vsu);
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (size == 1 && rdr.IsWritableData(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{addr:X}");
                }
            }
            if (baseExpr is MarkerExpr { Marker: MarkerKind.TypeInfo } && idxReg is null && disp is 0xAD or 0x60 or 0xBF or 0x70)
                return new MarkerExpr(MarkerKind.InitFlag, -1, "cctor_guard");
            if (_gotValues.Contains(baseExpr) && disp == 0 && idxReg is null) return baseExpr;
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null)
                return _slots.GetValueOrDefault(sp.Key + disp) ?? new NativeExpr($"stack[0x{sp.Key + disp:X}]", isF ? ValueKind.R4 : ValueKind.I4);
            var idx = idxReg is null ? null : ReadReg(idxReg);
            return _mem.Load(baseExpr, idx, 1, disp, size)
                   ?? new NativeExpr($"*({baseExpr.Describe()}+0x{disp:X})", isF ? ValueKind.R4 : ValueKind.I4);
        }

        private void StoreMemory(EmitContext ctx, in Arm32Insn ins, string memStr, int size, Expr value)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "sp")
            {
                _slots[disp - _spDelta] = value;
                return;
            }
            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr) return;
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null) { _slots[sp.Key + disp] = value; return; }
            if (idxReg is null && baseExpr.Kind == ValueKind.Ref && _mem.TypeDefOf(baseExpr.Type) is var ownerTd and >= 0)
            {
                if (_writtenStructSlice.Contains((ownerTd, disp))) return;
                if (value is FieldExpr { Instance: var srcStruct } && Expr.KindOf(srcStruct.Type) == ValueKind.Struct
                    && _mem.FindInstanceField(ownerTd, disp) is { } dstF && _mem.FieldRef(dstF) is { } dstFr
                    && _mem.FieldType(dstF, baseExpr.Type).FullName == srcStruct.Type?.FullName)
                {
                    baseExpr.Emit(ctx);
                    Expr.EmitAs(ctx, srcStruct, srcStruct.Type!);
                    ctx.IL.Add(CilOpCodes.Stfld, dstFr);
                    var structSz = _mem.ValueSize(srcStruct.Type!);
                    for (var off = 4; off < structSz; off += 4)
                        _writtenStructSlice.Add((ownerTd, disp + off));
                    return;
                }
            }
            var idx = idxReg is null ? null : ReadReg(idxReg);
            if (_mem.Store(ctx, baseExpr, idx, 1, disp, size, value)) return;
            Unsupported++;
            ctx.IL.Add(CilOpCodes.Ldstr, $"{ins.Mnemonic} {ins.Operands} ; value = {value.Describe()}");
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        }

        private void EmitCallTarget(EmitContext ctx, ulong targetVa)
        {
            var helperKind = _classifier.Classify(targetVa);
            if (helperKind is Arm32HelperKind.NullCheck or Arm32HelperKind.ClassInit
                or Arm32HelperKind.V16MethodInfo or Arm32HelperKind.V16TypeInfo or Arm32HelperKind.V16StringLiteral)
            {
                Elided++;
                ClobberVolatiles();
                return;
            }
            if (_sym.Map.SymbolAt(targetVa) is not null)
            {
                var r0 = ReadReg("r0");
                var recvType = r0 is NewObjExpr no ? no.Type : r0 is AddressExpr ae ? ae.Target.Type : r0.Type;
                var td = _mem.TypeDefOf(recvType);
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                    CallerMethodIndex: _shape.MethodIndex,
                    CrossCallerProfile: _helpers?.IcfProfile);
                var s = IcfResolver.Choose(_sym.Map.CandidatesAt(targetVa), td, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                    receiverIsNewObject: r0 is NewObjExpr { IsMaterialized: false },
                    receiverType: recvType, stubs: _stubs, module: _module,
                    context: icfCtx);
                if (EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex)) return;
            }
            if (ReadReg("r0") is MarkerExpr { Marker: MarkerKind.MethodInfo or MarkerKind.TypeInfo or MarkerKind.Il2CppType } or StringExpr
                || _helpers?.KindOf(targetVa) is Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.WriteBarrier)
            {
                Elided++;
                ClobberVolatiles();
                return;
            }
            Unresolved++;
            var name = _helpers?.ExportNames.GetValueOrDefault(targetVa) ?? $"sub_{targetVa - _sym.Registration.Reader.ImageBase:X}";
            ctx.IL.Add(CilOpCodes.Ldstr, name);
            Emit4Args(ctx);
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
            _regs["r0"] = StoreI64ToI32(ctx);
            ClobberVolatiles();
        }

        private bool EmitManagedCall(EmitContext ctx, int methodIndex, int specIndex)
        {
            if (methodIndex < 0 && specIndex >= 0 && specIndex < _sym.Registration.MethodSpecs.Count)
                methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
            if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;
            var baseShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
            var dummyThisWord = baseShape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis ? 1 : 0;
            var paramWords = baseShape.Parameters.Sum(pt => pt is ByReferenceTypeSignature ? 1
                : Expr.KindOf(pt) is ValueKind.I8 or ValueKind.R8 ? 2
                : Expr.KindOf(pt) == ValueKind.Struct ? Math.Max(1, (_mem.ValueSize(pt) + 3) / 4) : 1);
            var rPos = (baseShape.HasReturnBuffer ? 1 : 0) + (baseShape.IsStatic ? dummyThisWord : 1) + paramWords;
            var miExpr = rPos < 4 ? ReadReg($"r{rPos}") : _slots.GetValueOrDefault(4L * (rPos - 4) - _spDelta);
            if (miExpr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
                && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count && _sym.Registration.MethodSpecs[mu.Index].MethodDefinitionIndex == methodIndex)
                specIndex = mu.Index;

            var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
            if (target is null) return false;
            var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
            var rIdx = 0;
            var retPtr = shape.HasReturnBuffer ? ReadReg($"r{rIdx++}") : null;
            var thisExpr = shape.IsStatic ? null : ReadReg($"r{rIdx++}");
            if (shape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis) rIdx++;
            CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisExpr, _sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);

            if (thisExpr is not null)
            {
                var baseTarget = target is MethodSpecification ms ? ms.Method : target;
                var declSig = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                    ? ts
                    : _stubs.TypeRefFor(_module, _sym.Metadata.Methods[methodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType);
                if (shape.DeclaringIsValueType) new AddressExpr(thisExpr).Emit(ctx);
                else if (thisExpr is ConstExpr { Value: 0 }) ctx.IL.Add(CilOpCodes.Ldnull);
                else if (declSig is not null) Expr.EmitAs(ctx, thisExpr, declSig);
                else thisExpr.Emit(ctx);
            }
            for (var p = 0; p < shape.Parameters.Count; p++)
            {
                var pt = shape.Parameters[p];
                var arg = rIdx < 4 ? ReadReg($"r{rIdx}") : (_slots.GetValueOrDefault(4L * (rIdx - 4) - _spDelta) ?? new ConstExpr(0, ValueKind.I4));
                if (pt is not ByReferenceTypeSignature && Expr.KindOf(pt) == ValueKind.Struct)
                {
                    var wordCount = Math.Max(1, (_mem.ValueSize(pt) + 3) / 4);
                    if (arg is FieldExpr { Instance: var srcStruct } && srcStruct.Type?.FullName == pt.FullName)
                    {
                        arg = srcStruct;
                    }
                    else if (pt.FullName is "UnityEngine.Vector2" or "UnityEngine.Vector3" or "UnityEngine.Vector4" or "UnityEngine.Quaternion" or "UnityEngine.Color"
                        && wordCount is 2 or 3 or 4)
                    {
                        var lanes = new List<Expr>(wordCount);
                        var allFloat = true;
                        for (var c = 0; c < wordCount; c++)
                        {
                            var wIdx = rIdx + c;
                            var raw = wIdx < 4 ? ReadReg($"r{wIdx}") : (_slots.GetValueOrDefault(4L * (wIdx - 4) - _spDelta) ?? new ConstExpr(0, ValueKind.I4));
                            var fl = PackedFloatHelpers.AsFloat32(raw);
                            if (fl is null) { allFloat = false; break; }
                            lanes.Add(fl);
                        }
                        if (allFloat && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, pt, lanes))
                        {
                            rIdx += wordCount;
                            continue;
                        }
                    }
                    rIdx += wordCount;
                }
                else
                {
                    rIdx += Expr.KindOf(pt) is ValueKind.I8 or ValueKind.R8 ? 2 : 1;
                }
                Expr.EmitAs(ctx, arg, pt);
            }
            ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
            ClobberVolatiles();

            if (Expr.KindOf(shape.ReturnType) == ValueKind.Void) return true;
            if (shape.HasReturnBuffer && retPtr is StackAddrPlaceholder sp)
            {
                var local = NewLocal(shape.ReturnType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                var td = _mem.TypeDefOf(shape.ReturnType);
                if (td >= 0)
                {
                    var le = new LocalExpr(local);
                    foreach (var fl in _mem.FieldsOf(td).Where(f => !f.IsStatic))
                        if (_mem.StructField(le, td, fl.Offset) is { } sf) _slots[sp.Key + fl.Offset] = sf;
                }
                _regs["r0"] = new AddressExpr(new LocalExpr(local));
                return true;
            }
            var res = NewLocal(shape.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            _regs["r0"] = new LocalExpr(res);
            return true;
        }

        private void EmitReturn(EmitContext ctx)
        {
            var ret = _shape.ReturnType;
            var k = Expr.KindOf(ret);
            if (k == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
            if (_shape.HasReturnBuffer && _retBuf is not null) { ctx.IL.Add(CilOpCodes.Ldloc, _retBuf); ctx.IL.Add(CilOpCodes.Ret); return; }
            Expr.EmitAs(ctx, ReadReg(MethodShape.IsFloat(ret) && _regs.ContainsKey("s0") ? "s0" : "r0"), ret);
            ctx.IL.Add(CilOpCodes.Ret);
        }

        public void EmitDefaultReturn(EmitContext ctx)
        {
            var k = Expr.KindOf(_shape.ReturnType);
            if (k == ValueKind.I8) ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            else if (k == ValueKind.R4) ctx.IL.Add(CilOpCodes.Ldc_R4, 0f);
            else if (k == ValueKind.R8) ctx.IL.Add(CilOpCodes.Ldc_R8, 0d);
            else if (k == ValueKind.Ref) ctx.IL.Add(CilOpCodes.Ldnull);
            else if (k != ValueKind.Void) ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            ctx.IL.Add(CilOpCodes.Ret);
        }

        private void SpillOut(EmitContext ctx, Block b)
        {
            var ex = _exit[b] = [];
            foreach (var (r, e) in _regs)
            {
                var preEntry = b.Successors
                    .Select(s => _entryLocals.TryGetValue(s, out var m) && m.TryGetValue(r, out var el) ? el : null)
                    .FirstOrDefault(el => el is not null);
                if (preEntry is not null)
                {
                    if (!(e is LocalExpr preLe && preLe.Local == preEntry))
                    {
                        JoinPhiHelpers.EmitPhiValue(ctx, e, preEntry.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, preEntry);
                    }
                    ex[r] = new LocalExpr(preEntry);
                    continue;
                }
                if (!RegisterTracker.IsStorable(e) || e is ArgExpr or ConstExpr or FloatExpr or StringExpr) { ex[r] = e; continue; }
                var t = e.Type ?? (e.Kind == ValueKind.R4 ? _f.Single : e.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                if (!_spill.TryGetValue(r, out var l)) { l = NewLocal(t); _spill[r] = l; }
                if (e is LocalExpr le && le.Local == l) { ex[r] = e; continue; }
                if (!JoinPhiHelpers.AreCompatiblePhiTypes(l.VariableType, t, e, _mem))
                {
                    ex[r] = e;
                    continue;
                }
                Expr.EmitAs(ctx, e, l.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, l);
                ex[r] = new LocalExpr(l);
            }
            _exitAnchors[b] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null);
        }

        private void SpliceArm32PhiStore(EmitContext ctx, Block pred, Expr val, CilLocalVariable phiLocal)
        {
            var tempBody = new CilMethodBody();
            var tempCtx = new EmitContext(tempBody.Instructions, ctx.Module, ctx.Intrinsics)
            {
                Log = ctx.Log,
                InfoLog = ctx.InfoLog,
            };
            JoinPhiHelpers.EmitPhiValue(tempCtx, val, phiLocal.VariableType);
            tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal);
            var insList = tempBody.Instructions.ToArray();
            var anchor = _exitAnchors[pred].Anchor;
            var insertIdx = anchor is null ? 0 : -1;
            if (anchor is not null)
            {
                for (var i = 0; i < ctx.IL.Count; i++)
                    if (ReferenceEquals(ctx.IL[i], anchor)) { insertIdx = i + 1; break; }
                if (insertIdx < 0) insertIdx = ctx.IL.Count;
            }
            foreach (var ins in insList)
                ctx.IL.Insert(insertIdx++, ins);
            if (insList.Length > 0)
                _exitAnchors[pred] = (ctx, insList[^1]);
        }

        private static bool SameValue(Expr a, Expr b) => ReferenceEquals(a, b) || (a, b) switch
        {
            (LocalExpr x, LocalExpr y) => x.Local == y.Local,
            (ConstExpr x, ConstExpr y) => x.Value == y.Value && x.Kind == y.Kind,
            (FloatExpr x, FloatExpr y) => x.Value.Equals(y.Value) && x.Kind == y.Kind,
            (StringExpr x, StringExpr y) => x.Value == y.Value,
            (ArgExpr x, ArgExpr y) => x.Parameter == y.Parameter,
            (MarkerExpr x, MarkerExpr y) => x.Marker == y.Marker && x.Index == y.Index,
            _ => false,
        };

        private static List<string> ExpandVfpRegList(string listStr)
        {
            var inner = listStr.Trim().Trim('{', '}');
            var result = new List<string>();
            foreach (var part in inner.Split(','))
            {
                var tok = part.Trim();
                var dash = tok.IndexOf('-');
                if (dash > 0)
                {
                    var a = tok[..dash].Trim();
                    var b = tok[(dash + 1)..].Trim();
                    if (a.Length >= 2 && b.Length >= 2 && a[0] == b[0]
                        && int.TryParse(a[1..], out var start) && int.TryParse(b[1..], out var end)
                        && end >= start && end - start <= 32)
                    {
                        for (var k = start; k <= end; k++) result.Add($"{a[0]}{k}");
                        continue;
                    }
                }
                if (tok.Length > 0) result.Add(tok);
            }
            return result;
        }

        private Expr BuildBranchCondition(in Arm32Insn ins, string cond)
        {
            if (cond is "cbz" or "cbnz")
            {
                var rName = ins.Operands.Split(',')[0].Trim();
                var rv = ReadReg(rName);
                if (rv is MarkerExpr { Marker: MarkerKind.InitFlag }) return rv;
                return new CompareExpr(cond == "cbz" ? Condition.Eq : Condition.Ne, rv, new ConstExpr(0, rv.Kind == ValueKind.Ref ? ValueKind.Ref : ValueKind.I4));
            }
            if (_flagL is MarkerExpr { Marker: MarkerKind.InitFlag }) return _flagL;
            var l = _flagL ?? new ConstExpr(0, ValueKind.I4);
            var r = _flagR ?? new ConstExpr(0, l.Kind == ValueKind.R4 ? ValueKind.R4 : ValueKind.I4);
            var c = cond switch
            {
                "eq" => Condition.Eq,
                "ne" => Condition.Ne,
                "lt" or "mi" => Condition.Lt,
                "le" or "ls" => _flagsFloat || cond == "le" ? Condition.Le : Condition.LeUn,
                "gt" => Condition.Gt,
                "ge" or "pl" => Condition.Ge,
                "hi" => _flagsFloat ? Condition.Gt : Condition.GtUn,
                "lo" or "cc" => _flagsFloat ? Condition.Lt : Condition.LtUn,
                "hs" or "cs" => _flagsFloat ? Condition.Ge : Condition.GeUn,
                _ => Condition.Ne,
            };
            return new CompareExpr(c, l, r);
        }

        private Expr ReadOperand(in Arm32Insn ins, string text, bool preferFloat)
        {
            text = text.Trim();
            if (text.StartsWith('#'))
            {
                var s = text.AsSpan(1).Trim();
                if (preferFloat && !s.StartsWith("0x", StringComparison.OrdinalIgnoreCase) && float.TryParse(s, NumberStyles.Float, CultureInfo.InvariantCulture, out var f))
                    return new FloatExpr(f, true);
                if (TryParseImm(text, out var imm))
                    return preferFloat ? new FloatExpr(imm, true) : new ConstExpr(imm, ValueKind.I4);
            }
            return ReadReg(text);
        }

        private Expr ReadReg(string name)
        {
            name = name.Trim();
            if (_regs.TryGetValue(name, out var e)) return e;
            return new NativeExpr(name, name.StartsWith('s') ? ValueKind.R4 : ValueKind.I4);
        }

        private Expr UsageValue(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.StringLiteral => new StringExpr(_sym.Metadata.GetStringLiteral(u.Index), _f.String),
            MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
                u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
                _sym.Registration.TryGetType(u.Index, out var t) ? _sym.Names.ResolveTypeDefIndex(t) : -1, _sym.DescribeUsage(u), usage: u),
            _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, _sym.DescribeUsage(u), usage: u),
        };

        private ulong PcVal(ulong insAddr) => _isThumb ? ((insAddr + 4) & ~3UL) : (insAddr + 8);
        private LocalExpr StoreI64ToI32(EmitContext ctx) { var l = NewLocal(_f.Int64); ctx.IL.Add(CilOpCodes.Stloc, l); return new LocalExpr(l); }
        private void Emit4Args(EmitContext ctx)
        {
            for (var i = 0; i < 4; i++)
            {
                if (_regs.TryGetValue($"r{i}", out var e) && !e.IsMarker) Expr.EmitAs(ctx, e, _f.Int64);
                else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            }
        }
        private void ClobberVolatiles() { foreach (var r in new[] { "r0", "r1", "r2", "r3", "r12", "s0", "s1", "s2", "s3" }) _regs.Remove(r); }

        private static string StripConditionSuffix(string m, out string? cond)
        {
            cond = null;
            if (m.Length >= 5 && m is not ("ldrsb" or "ldrsh" or "vsqrt.f32" or "vadd.f32" or "vsub.f32" or "vmul.f32" or "vdiv.f32" or "vmla.f32" or "vmls.f32" or "vcmp.f32" or "vmov.f32" or "vmov.f64" or "vld1.32" or "vld1.64" or "vld1.8" or "vst1.32" or "vst1.64" or "vst1.8"))
            {
                var tail = m[^2..];
                if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl")
                {
                    cond = tail;
                    return m[..^2];
                }
            }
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

        private static void ParseMem(string memStr, out string baseReg, out string? indexReg, out long disp)
        {
            baseReg = "r0"; indexReg = null; disp = 0;
            var l = memStr.IndexOf('[');
            var r = memStr.IndexOf(']');
            if (l < 0 || r <= l) return;
            var inner = memStr[(l + 1)..r].Split(',');
            baseReg = inner[0].Trim();
            if (inner.Length >= 2)
            {
                var p1 = inner[1].Trim();
                if (TryParseImm(p1, out var imm)) disp = imm;
                else indexReg = p1;
            }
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
}
