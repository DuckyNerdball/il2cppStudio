using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>Per-target call-site statistics gathered by <see cref="CallSiteScanner"/>.</summary>
public sealed class CallSiteStats
{
    public int Sites, WriteBarrierShape, FollowedByInt3, FollowedByTrap, RcxSetJustBefore, RdxFromTypeInfo, RcxLeaUsage, RaxUsedAfter, FollowedByIndirectCallAtRax, RcxLeaStack, RcxFromTypeInfo, Xmm0SetBefore, Xmm1SetBefore, FollowedByRad2Deg, FollowedByInitFlagWrite, MemZeroShape;
    public readonly ConcurrentDictionary<ulong, int> NextCalls = new();
    public void Inc(ref int field) => Interlocked.Increment(ref field);
}

/// <summary>
/// Scans the code of every metadata method and records, for each call target that is not itself a metadata
/// method, how it is called. Thresholds over these counts classify helpers on any Unity version.
/// </summary>
public static class CallSiteScanner
{
    public static ConcurrentDictionary<ulong, CallSiteStats> Scan(NativeSymbolizer sym, Disassembly.X64Disassembler disasm, NativeAbi abi = NativeAbi.Win64)
    {
        var stats = new ConcurrentDictionary<ulong, CallSiteStats>();
        var starts = sym.Map.Symbols.Values.Where(s => s.MethodSpecIndex < 0).Select(s => s.Va).Distinct().ToList();
        Parallel.ForEach(starts, va =>
        {
            var fn = disasm.Disassemble(va, 0x4000);
            var ins = fn.Instructions;
            for (var i = 0; i < ins.Count; i++)
            {
                var isCall = ins[i].Mnemonic == Mnemonic.Call;
                var isTailJmp = !isCall && ins[i].Mnemonic == Mnemonic.Jmp
                    && ins[i].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && (ins[i].NearBranchTarget < fn.StartVa || ins[i].NearBranchTarget >= fn.EndVa);
                if (!isCall && !isTailJmp) continue;
                if (ins[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
                var target = ins[i].NearBranchTarget;
                if (sym.Map.SymbolAt(target) is not null) continue;
                Record(stats.GetOrAdd(target, _ => new CallSiteStats()), ins, i, sym, ArgumentLocations.IntArg(0, abi), ArgumentLocations.IntArg(1, abi), isTailJmp);
            }
        });
        return stats;
    }

    private static void Record(CallSiteStats s, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym, Register a0, Register a1, bool isTailJmp = false)
    {
        var is32 = sym.Registration.Reader.PointerSize == 4;
        s.Inc(ref s.Sites);
        if (i + 1 < ins.Count && ins[i + 1].Mnemonic == Mnemonic.Int3) s.Inc(ref s.FollowedByInt3);
        // Cold trap blocks chain several no-return calls back to back (call A; call B; int3).
        // Clang emits no int3 after a no-return call: the next bytes are another trap call or nop padding.
        if (isTailJmp && (i + 1 >= ins.Count || ins[i + 1].Mnemonic is Mnemonic.Int3 or Mnemonic.Nop or Mnemonic.Ud2))
            s.Inc(ref s.FollowedByTrap);
        else if (!isTailJmp && (i + 1 >= ins.Count || ins[i + 1].Mnemonic is Mnemonic.Int3 or Mnemonic.Call or Mnemonic.Nop or Mnemonic.Ud2))
            s.Inc(ref s.FollowedByTrap);

        if (a0 != Register.None)
        {
            if (i > 0 && ins[i - 1].Op0Kind == OpKind.Register && ins[i - 1].Op0Register.GetFullRegister() == a0) s.Inc(ref s.RcxSetJustBefore);

            // Write barrier: `mov [B+D], r` and `lea rcx, [B+D]` among the preceding instructions.
            Instruction? lea = null;
            for (var k = i - 1; k >= Math.Max(0, i - 4); k--)
                if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register == a0 && !ins[k].IsIPRelativeMemoryOperand) { lea = ins[k]; break; }
            if (lea is { } l)
                for (var k = i - 1; k >= Math.Max(0, i - 5); k--)
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemoryBase == l.MemoryBase && ins[k].MemorySize.GetSize() == 8
                        && ins[k].MemoryIndex == l.MemoryIndex && ins[k].MemoryDisplacement64 == l.MemoryDisplacement64 + LeaAdjust(ins, i, a0)) { s.Inc(ref s.WriteBarrierShape); break; }

            if (SourceUsage(ins, i, a1, sym) is { Kind: MetadataUsageKind.TypeInfo }) s.Inc(ref s.RdxFromTypeInfo);
            if (SourceUsage(ins, i, a0, sym) is { Kind: MetadataUsageKind.TypeInfo }) s.Inc(ref s.RcxFromTypeInfo);
            if (i > 0 && ins[i - 1].Mnemonic == Mnemonic.Lea && ins[i - 1].Op0Register == a0 && ins[i - 1].MemoryBase == Register.RSP)
                s.Inc(ref s.RcxLeaStack);
            var rcxUsage = false;
            for (var k = i - 1; k >= Math.Max(0, i - 3); k--)
            {
                if (ins[k].Mnemonic == Mnemonic.Call) break;
                if (ins[k].Op0Register == a0 && ins[k].IsIPRelativeMemoryOperand
                    && (ins[k].Mnemonic == Mnemonic.Lea && sym.TryGetUsage(ins[k].IPRelativeMemoryAddress, out _)
                        || ins[k].Mnemonic == Mnemonic.Mov && sym.TryGetUsage(sym.Registration.Reader.ReadPointer(ins[k].IPRelativeMemoryAddress), out _)))   // PIC: GOT slot → usage
                { s.Inc(ref s.RcxLeaUsage); rcxUsage = true; break; }
            }
            if (!rcxUsage && SourceUsage(ins, i, a0, sym, window: 6) is not null) s.Inc(ref s.RcxLeaUsage);
        }
        else
        {
            RecordWin32Args(s, ins, i, sym);
        }

        var xmm0Seen = false;
        var xmm1Seen = false;
        for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
        {
            if (ins[k].Op0Kind != OpKind.Register) continue;
            var full = ins[k].Op0Register.GetFullRegister();
            if (!xmm0Seen && full == Register.ZMM0) { s.Inc(ref s.Xmm0SetBefore); xmm0Seen = true; }
            if (!xmm1Seen && full == Register.ZMM1) { s.Inc(ref s.Xmm1SetBefore); xmm1Seen = true; }
        }

        var flagCheckStart = i + 1;
        if (flagCheckStart < ins.Count && ins[flagCheckStart].Mnemonic == Mnemonic.Add
            && ins[flagCheckStart].Op0Kind == OpKind.Register && ins[flagCheckStart].Op0Register == Register.ESP)
            flagCheckStart++;
        if (flagCheckStart < ins.Count && ins[flagCheckStart].Mnemonic == Mnemonic.Mov && ins[flagCheckStart].MemorySize.GetSize() == 1
            && ins[flagCheckStart].Op1Kind is OpKind.Immediate8 or OpKind.Immediate32 && ins[flagCheckStart].GetImmediate(1) == 1)
        {
            var flagAddr = StaticAddr(ins[flagCheckStart], is32);
            if (flagAddr != 0 && sym.Registration.Reader.IsWritableData(flagAddr))
                s.Inc(ref s.FollowedByInitFlagWrite);
        }

        var raxSeen = false;
        for (var k = i + 1; k < Math.Min(ins.Count, i + 10); k++)
        {
            if (k < i + 5 && ins[k].Mnemonic is Mnemonic.Mulss or Mnemonic.Vmulss)
            {
                var cAddr = StaticAddr(ins[k], is32);
                if (cAddr != 0)
                {
                    var fb = sym.Registration.Reader.Slice(cAddr, 4);
                    if (fb.Length == 4 && System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(fb) == 0x42652EE1u)
                        s.Inc(ref s.FollowedByRad2Deg);
                }
            }
            if (!raxSeen && OverwritesRaxWithoutReading(ins[k]))
            { raxSeen = true; }
            if (!raxSeen && ((ins[k].Op1Kind == OpKind.Register && ins[k].Op1Register.GetFullRegister() == Register.RAX)
                || (ins[k].Mnemonic == Mnemonic.Push && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == Register.RAX)
                || (ins[k].Mnemonic == Mnemonic.Test && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == Register.RAX)))
            { s.Inc(ref s.RaxUsedAfter); raxSeen = true; }
            if (ins[k].Mnemonic is Mnemonic.Jmp or Mnemonic.Ret or Mnemonic.Retf) break;
            if (ins[k].Mnemonic == Mnemonic.Call)
            {
                if (ins[k].Op0Kind == OpKind.Memory && BlockGraph.Normalize(ins[k].MemoryBase) == Register.RAX && ins[k].MemoryDisplacement64 == 0)
                    s.Inc(ref s.FollowedByIndirectCallAtRax);
                if (ins[k].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32) s.NextCalls.AddOrUpdate(ins[k].NearBranchTarget, 1, (_, n) => n + 1);
                break;
            }
        }
    }

    private static bool OverwritesRaxWithoutReading(in Instruction ins)
    {
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetFullRegister() != Register.RAX) return false;
        if (ins.Mnemonic == Mnemonic.Xor && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == Register.RAX) return true;
        if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Lea)) return false;
        if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == Register.RAX) return false;
        if (ins.Op1Kind == OpKind.Memory && (ins.MemoryBase.GetFullRegister() == Register.RAX || ins.MemoryIndex.GetFullRegister() == Register.RAX)) return false;
        return true;
    }

    private static ulong StaticAddr(in Instruction ins, bool is32)
    {
        if (ins.IsIPRelativeMemoryOperand) return ins.IPRelativeMemoryAddress;
        if (is32 && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 != 0)
            return ins.MemoryDisplacement32;
        return 0;
    }

    private static void RecordWin32Args(CallSiteStats s, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym)
    {
        // Collect up to 3 most-recent `push` arguments immediately preceding the call.
        Span<int> pushes = [-1, -1, -1];
        var pushCount = 0;
        for (var k = i - 1; k >= Math.Max(0, i - 10) && pushCount < 3; k--)
        {
            var x = ins[k];
            if (x.FlowControl != FlowControl.Next) break;
            if (x.Mnemonic == Mnemonic.Push) pushes[pushCount++] = k;
        }
        if (pushCount == 0) return;

        var p0 = pushes[0];
        s.Inc(ref s.RcxSetJustBefore);

        // arg0 usage: `push imm32` (MetadataInit) or `push dword ptr [TypeInfo]` / `mov r,[TypeInfo]; push r` (ObjectNew).
        var push0 = ins[p0];
        if (push0.Op0Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && sym.TryGetUsage(unchecked((uint)push0.GetImmediate(0)), out _))
        {
            s.Inc(ref s.RcxLeaUsage);
        }
        else if (push0.Op0Kind == OpKind.Memory && push0.MemoryBase == Register.None && push0.MemoryIndex == Register.None
            && sym.TryGetUsage(push0.MemoryDisplacement32, out var pu))
        {
            s.Inc(ref s.RcxLeaUsage);
            if (pu.Kind == MetadataUsageKind.TypeInfo) s.Inc(ref s.RcxFromTypeInfo);
        }
        else if (push0.Op0Kind == OpKind.Register)
        {
            var r0 = push0.Op0Register.GetFullRegister();
            var srcU = SourceUsage(ins, p0, r0, sym, window: 6);
            if (srcU is { Kind: MetadataUsageKind.TypeInfo })
            {
                s.Inc(ref s.RcxLeaUsage);
                s.Inc(ref s.RcxFromTypeInfo);
            }
            else if (srcU is not null)
            {
                s.Inc(ref s.RcxLeaUsage);
            }

            // WriteBarrier: `mov [B+D], val; lea r, [B+D]; push r; call` OR `push ptrReg; mov [ptrReg], val; call`
            Instruction? lea = null;
            for (var k = p0 - 1; k >= Math.Max(0, p0 - 4); k--)
            {
                if (ins[k].FlowControl != FlowControl.Next) break;
                if (ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == r0)
                {
                    if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].MemoryBase != Register.None) lea = ins[k];
                    break;
                }
            }
            var wbar = false;
            if (lea is { } l)
            {
                if (l.MemoryBase is Register.EBP or Register.ESP && l.MemoryIndex == Register.None)
                    s.Inc(ref s.RcxLeaStack);
                for (var k = i - 1; k >= Math.Max(0, i - 7); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemorySize.GetSize() == 4
                        && ins[k].MemoryBase == l.MemoryBase && ins[k].MemoryIndex == l.MemoryIndex
                        && ins[k].MemoryDisplacement32 == l.MemoryDisplacement32)
                    { wbar = true; break; }
                }
            }
            else
            {
                for (var k = i - 1; k >= Math.Max(0, p0 - 3); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemorySize.GetSize() == 4
                        && ins[k].MemoryBase.GetFullRegister() == r0 && ins[k].MemoryIndex == Register.None && ins[k].MemoryDisplacement32 == 0)
                    { wbar = true; break; }
                }
            }
            if (wbar) s.Inc(ref s.WriteBarrierShape);
        }

        // arg1 (`pushes[1]`): Cast TypeInfo, or MemZero (dst=&stack, arg1=0, arg2=constSize)
        if (pushCount >= 2)
        {
            var p1 = pushes[1];
            var push1 = ins[p1];
            if (push1.Op0Kind == OpKind.Memory && push1.MemoryBase == Register.None && push1.MemoryIndex == Register.None
                && sym.TryGetUsage(push1.MemoryDisplacement32, out var pu1) && pu1.Kind == MetadataUsageKind.TypeInfo)
                s.Inc(ref s.RdxFromTypeInfo);
            else if (push1.Op0Kind == OpKind.Register && SourceUsage(ins, p1, push1.Op0Register.GetFullRegister(), sym, window: 6) is { Kind: MetadataUsageKind.TypeInfo })
                s.Inc(ref s.RdxFromTypeInfo);

            if (pushCount >= 3 && push0.Op0Kind == OpKind.Register && IsConstPush(push1, 0) && IsConstPush(ins[pushes[2]])
                && push0.Op0Register.GetFullRegister() is var dstR)
            {
                for (var k = p0 - 1; k >= Math.Max(0, p0 - 4); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register.GetFullRegister() == dstR)
                    {
                        s.Inc(ref s.MemZeroShape);
                        break;
                    }
                    if (ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == dstR) break;
                }
            }
        }
    }

    private static bool IsConstPush(in Instruction ins, ulong? requiredValue = null)
    {
        if (ins.Op0Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate16))
            return false;
        return requiredValue is null || ins.GetImmediate(0) == requiredValue.Value;
    }

    /// <summary>Clang splits the barrier address: <c>lea rdi, [rax+rcx*8]; add rdi, 20h</c>. Sum of such adds before the call.</summary>
    private static ulong LeaAdjust(IReadOnlyList<Instruction> ins, int call, Register a0)
    {
        ulong sum = 0;
        for (var k = call - 1; k >= Math.Max(0, call - 4); k--)
        {
            if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register == a0) break;
            if (ins[k].Mnemonic == Mnemonic.Add && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register == a0 && ins[k].Op1Kind != OpKind.Register)
                sum += ins[k].GetImmediate(1);
        }
        return sum;
    }

    /// <summary>Runtime-metadata usage a register was loaded from shortly before index <paramref name="i"/> (one reg→reg hop).</summary>
    public static MetadataUsage? SourceUsage(IReadOnlyList<Instruction> ins, int i, Register reg, NativeSymbolizer sym, int window = 8)
    {
        var deref = false;   // PIC: `mov rdi, [rip+GOT]; mov rdi, [rdi]` - the GOT slot points at the usage global
        for (var k = i - 1; k >= Math.Max(0, i - window); k--)
        {
            var x = ins[k];
            if (x.Mnemonic == Mnemonic.Call) return null;
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != reg) continue;
            if (x.Mnemonic is Mnemonic.Mov or Mnemonic.Lea)
            {
                var addr = StaticAddr(x, sym.Registration.Reader.PointerSize == 4);
                if (addr != 0)
                {
                    if (sym.TryGetUsage(addr, out var u)) return u;
                    if (deref && x.Mnemonic == Mnemonic.Mov && sym.TryGetUsage(sym.Registration.Reader.ReadPointer(addr), out var gu)) return gu;
                    return null;
                }
            }
            if (x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Immediate32 && sym.Registration.Reader.PointerSize == 4
                && sym.TryGetUsage(unchecked((uint)x.GetImmediate(1)), out var immU))
                return immU;
            if (x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Register) { reg = x.Op1Register.GetFullRegister(); continue; }
            if (!deref && x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Memory && x.MemoryIndex == Register.None && x.MemoryDisplacement64 == 0
                && x.MemoryBase != Register.RIP) { reg = x.MemoryBase.GetFullRegister(); deref = true; continue; }
            return null;
        }
        return null;
    }
}
