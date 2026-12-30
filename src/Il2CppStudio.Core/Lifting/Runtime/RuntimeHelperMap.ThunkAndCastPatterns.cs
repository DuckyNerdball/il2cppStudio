using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

public sealed partial class RuntimeHelperMap
{
    /// <summary>
    /// No-return helper (raise / throw null-reference / index-out-of-range): following direct jumps (thunks), the body
    /// contains no <c>ret</c> and no indirect jump, and ends in calls. Compilers without trap padding (Clang) need this,
    /// since call sites are not followed by <c>int3</c>.
    /// </summary>
    private static bool IsSysVNoReturnThunk(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x20).Instructions;
        if (fn.Count < 2) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Kind != OpKind.Register || fn[0].Op0Register != Register.RAX)
            return false;
        if (fn[1].Mnemonic != Mnemonic.Call || fn[1].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        return NeverReturns(disasm, fn[1].NearBranchTarget);
    }

    private static bool NeverReturns(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x400).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }
            var calls = 0;
            ulong furthestTarget = 0;
            for (var k = 0; k < fn.Count; k++)
            {
                var i = fn[k];
                if (i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) return false;
                if (i.Mnemonic == Iced.Intel.Mnemonic.Jmp && i.Op0Kind is not (Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)) return false;
                if (i.FlowControl is Iced.Intel.FlowControl.ConditionalBranch or Iced.Intel.FlowControl.UnconditionalBranch
                    && i.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
                {
                    if (i.NearBranchTarget < fn[0].IP || i.NearBranchTarget > fn[^1].IP) return false;   // tail jump elsewhere may return
                    furthestTarget = Math.Max(furthestTarget, i.NearBranchTarget);
                }
                if (i.Mnemonic != Iced.Intel.Mnemonic.Call) continue;
                calls++;
                // Function end without a function table: a call followed by padding with no branch beyond it.
                var next = k + 1 < fn.Count ? fn[k + 1] : default;
                if ((k + 1 >= fn.Count || next.Mnemonic is Iced.Intel.Mnemonic.Nop or Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2) && furthestTarget <= i.IP)
                    return true;
            }
            return calls > 0 && fn.Count < 200;
        }
        return false;
    }

    /// <summary>
    /// The statically linked MSVC C++ throw entry: it builds the EH parameter
    /// block (magic 0x19930520-22) on the stack and raises SEH code
    /// 0xE06D7363, so both constants appear as immediates in one no-return
    /// body. Import-based identification never sees it on PE images, where
    /// the CRT is linked into the image rather than imported.
    /// </summary>
    internal static bool IsMsvcCxxThrowInstructions(IReadOnlyList<Instruction> fn)
    {
        var hasSehCode = false;
        var hasEhMagic = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) return false;
            for (var op = 0; op < ins.OpCount; op++)
            {
                if (ins.GetOpKind(op) is not (OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32
                        or OpKind.Immediate64 or OpKind.Immediate8to16 or OpKind.Immediate8to32
                        or OpKind.Immediate8to64 or OpKind.Immediate32to64))
                    continue;
                var imm = ins.GetImmediate(op);
                if (imm == 0xE06D7363) hasSehCode = true;
                if ((imm & 0x1FFFFFFF) is >= 0x19930520 and <= 0x19930522) hasEhMagic = true;
            }
        }
        return hasSehCode && hasEhMagic;
    }

    private static bool EndsInInt3Trap(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        if (fn.Count is < 2 or > 12) return false;
        return fn[^1].Mnemonic is Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2
            && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Call)
            && !fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf);
    }

    private static bool IsScopeGuardDestructor(X64Disassembler disasm, ulong va, int ifaceCountOff)
    {
        var ins = disasm.Disassemble(va, 0x200).Instructions;
        return ins.Count <= 60 && ins.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Movzx && i.Op1Kind == Iced.Intel.OpKind.Memory && (long)i.MemoryDisplacement64 == ifaceCountOff);
    }

    /// <summary>
    /// Exact Win64 auto-generated <c>finally</c> <c>IDisposable</c> cleanup guard (e.g. from <c>foreach</c>):
    /// saves <c>rcx</c>, double-derefs the enumerator slot, calls <see cref="RuntimeHelperKind.IsInst"/> against
    /// <c>System.IDisposable</c>, stores the result into <c>[saved+8]</c>, null-tests it, and if non-null calls
    /// <see cref="RuntimeHelperKind.InterfaceLookup"/> (or <see cref="RuntimeHelperKind.IfaceSlotTailCall"/>) for
    /// slot 0 of the same <c>System.IDisposable</c> global and invokes <c>jmp/call [rax]</c>.
    /// </summary>
    internal static bool IsAutoFinallyDisposeGuardInstructions(
        IReadOnlyList<Instruction> fn,
        Func<ulong, RuntimeHelperKind> kindOf,
        Func<ulong, bool> isDisposableTypeInfo)
    {
        var retIdx = -1;
        for (var i = 0; i < fn.Count && i < 36; i++)
        {
            if (fn[i].Mnemonic is Mnemonic.Ret or Mnemonic.Retf) { retIdx = i; break; }
            if (fn[i].Mnemonic == Mnemonic.Int3) return false;
        }
        if (retIdx is < 14 or >= 36) return false;

        var savedReg = Register.None;
        var slotPtrReg = Register.None;
        ulong disposableGlobal = 0;
        var sawDoubleDeref = false;
        var sawIsInst = false;
        var sawStoreSlot8 = false;
        var sawNullTestSlot8 = false;
        var sawSlotZero = false;
        var sawSameDisposable = false;
        var sawLookup = false;
        var sawDispatch = false;

        for (var i = 0; i < retIdx; i++)
        {
            var ins = fn[i];
            if (savedReg == Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op1Register == Register.RCX
                && ins.Op0Register is Register.RBX or Register.RDI or Register.RSI or >= Register.R12 and <= Register.R15)
            {
                savedReg = ins.Op0Register;
                continue;
            }
            if (!sawIsInst && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
                && ins.MemoryBase == Register.RCX)
            {
                sawDoubleDeref = true;
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                && ins.IsIPRelativeMemoryOperand && isDisposableTypeInfo(ins.IPRelativeMemoryAddress))
            {
                if (!sawIsInst) disposableGlobal = ins.IPRelativeMemoryAddress;
                else if (ins.IPRelativeMemoryAddress == disposableGlobal) sawSameDisposable = true;
                continue;
            }
            if (ins.FlowControl == FlowControl.Call && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                var k = kindOf(ins.NearBranchTarget);
                if (!sawIsInst && k == RuntimeHelperKind.IsInst && sawDoubleDeref && disposableGlobal != 0)
                    sawIsInst = true;
                else if (sawNullTestSlot8 && sawSameDisposable && sawSlotZero
                    && k is RuntimeHelperKind.InterfaceLookup or RuntimeHelperKind.IfaceSlotTailCall)
                    sawLookup = true;
                else
                    return false;
                continue;
            }
            if (sawIsInst && !sawStoreSlot8 && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == savedReg && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 8)
            {
                slotPtrReg = ins.Op0Register.GetFullRegister();
                continue;
            }
            if (sawIsInst && !sawStoreSlot8 && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                && ((ins.MemoryBase == savedReg && ins.MemoryDisplacement64 == 8)
                    || (slotPtrReg != Register.None && ins.MemoryBase.GetFullRegister() == slotPtrReg && ins.MemoryDisplacement64 == 0))
                && ins.Op1Kind == OpKind.Register && ins.Op1Register == Register.RAX)
            {
                sawStoreSlot8 = true;
                continue;
            }
            if (sawStoreSlot8 && !sawNullTestSlot8 && ins.Mnemonic == Mnemonic.Cmp
                && ins.Op0Kind == OpKind.Memory && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32
                && ins.GetImmediate(1) == 0)
            {
                sawNullTestSlot8 = true;
                continue;
            }
            if (sawNullTestSlot8 && ins.Mnemonic == Mnemonic.Xor
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register && ins.Op0Register is Register.ECX or Register.RCX)
            {
                sawSlotZero = true;
                continue;
            }
            if (sawLookup && ins.FlowControl is FlowControl.IndirectBranch or FlowControl.IndirectCall
                && ins.Op0Kind == OpKind.Memory && ins.MemoryBase == Register.RAX
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0)
            {
                sawDispatch = true;
                continue;
            }
        }
        return savedReg != Register.None && sawIsInst && sawStoreSlot8 && sawNullTestSlot8
            && sawSlotZero && sawSameDisposable && sawLookup && sawDispatch;
    }

    /// <summary>
    /// The out-of-line array-store covariance check: null-test the value, read <c>arr->klass->element_class</c>, call the
    /// cast helper and trap through an exception factory when it returns null. It writes nothing, so eliding it leaves the
    /// <c>stelem.ref</c> - which performs the same check - as the only observable behavior.
    /// </summary>
    private static bool IsArrayStoreCheck(X64Disassembler disasm, ulong va, int elementClassOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 30) return false;
        var testsValueForNull = false;
        var readsElementClass = false;
        var callsCastHelper = false;
        var returns = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op0Register == ins.Op1Register
                && ins.Op0Register is Iced.Intel.Register.RDX or Iced.Intel.Register.EDX)
                testsValueForNull = true;
            if (ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryIndex == Iced.Intel.Register.None
                && (long)ins.MemoryDisplacement64 == elementClassOffset && elementClassOffset != 0)
                readsElementClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsCastHelper = true;
        }
        return returns && testsValueForNull && readsElementClass && callsCastHelper;
    }

    /// <summary>
    /// The type-test helper that returns the object itself or null: it null-tests the first argument, reads
    /// <c>[object]</c> for the object's class, calls the assignability routine, and has at least one path that returns
    /// zero. Throwing variants call a raise helper instead, so requiring a zeroed return path keeps them out.
    /// </summary>
    private static bool IsInstHelper(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x400).Instructions;
        // The call target is often a `jmp` thunk (optionally zeroing an unused trailing arg such as `xor r8d, r8d; jmp impl`).
        for (var hop = 0; hop < 4 && fn.Count > 0; hop++)
        {
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].NearBranchTarget != 0)
            {
                fn = disasm.Disassemble(fn[0].NearBranchTarget, 0x400).Instructions;
                continue;
            }
            if (fn.Count <= 4
                && fn[0] is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } x0
                && x0.Op0Register == x0.Op1Register
                && x0.Op0Register is Register.R8D or Register.R8 or Register.R9D or Register.R9
                && fn[1] is { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 } j1
                && j1.NearBranchTarget != 0)
            {
                fn = disasm.Disassemble(j1.NearBranchTarget, 0x400).Instructions;
                continue;
            }
            break;
        }
        if (fn.Count is < 12 or > 240) return false;
        var testsObject = false;
        var readsObjectClass = false;
        var callsAssignability = false;
        var returnsNull = false;
        var returnsObject = false;
        var rets = 0;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && i + 1 < fn.Count
                && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op0Register == Iced.Intel.Register.RCX
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op1Register == Iced.Intel.Register.RCX)
                testsObject = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && ins.MemoryDisplacement64 == 0
                && ins.MemoryBase == Iced.Intel.Register.RCX)
                readsObjectClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsAssignability = true;
            // xor eax,eax is the "not assignable → null" path; the compiler may still restore callee-saved
            // registers between it and the ret.
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Xor && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.EAX && ins.Op1Register == Iced.Intel.Register.EAX)
                returnsNull = true;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) rets++;
            // The object may be saved in any callee-saved register and returned by
            // mov or cmove depending on the build's allocation.
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Mov or Iced.Intel.Mnemonic.Cmove && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.RAX && ins.Op1Kind == Iced.Intel.OpKind.Register)
                returnsObject = true;
        }
        return testsObject && readsObjectClass && callsAssignability && returnsNull && returnsObject && rets >= 2;
    }

    /// <summary>
    /// <c>__chkstk</c>-style stack probe: it walks the guard pages down from the TEB stack limit before a dynamic stack
    /// allocation, so it has no CIL and cannot fail. The <c>gs:[10]</c> read is MSVC's stack-limit access on Win64,
    /// while Win32 uses <c>__alloca_probe_16</c> / <c>__alloca_probe_8</c> or <c>fs:[4/8]</c>.
    /// </summary>
    internal static bool IsStackProbe(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            var res = ClassifyStackProbe(fn, out var tailTarget);
            if (res == true) return true;
            if (tailTarget != 0) { va = tailTarget; continue; }
            return false;
        }
        return false;
    }

    internal static bool IsPreservingStackProbe(ReadOnlySpan<byte> code)
    {
        // This Win64 leaf preserves RAX and both scratch registers. Match the complete body,
        // including both internal branches and the balanced return, before eliding its clobbers.
        ReadOnlySpan<byte> body = [
            0x48, 0x83, 0xEC, 0x10, 0x4C, 0x89, 0x14, 0x24, 0x4C, 0x89, 0x5C, 0x24, 8,
            0x4D, 0x33, 0xDB, 0x4C, 0x8D, 0x54, 0x24, 0x18, 0x4C, 0x2B, 0xD0, 0x4D, 0x0F, 0x42, 0xD3,
            0x65, 0x4C, 0x8B, 0x1C, 0x25, 0x10, 0, 0, 0, 0x4D, 0x3B, 0xD3, 0xF2, 0x73, 0x17,
            0x66, 0x41, 0x81, 0xE2, 0, 0xF0, 0x4D, 0x8D, 0x9B, 0, 0xF0, 0xFF, 0xFF, 0x41, 0xC6, 3, 0,
            0x4D, 0x3B, 0xD3, 0xF2, 0x75, 0xEF, 0x4C, 0x8B, 0x14, 0x24, 0x4C, 0x8B, 0x5C, 0x24, 8,
            0x48, 0x83, 0xC4, 0x10, 0xF2, 0xC3];
        return code.StartsWith(body);
    }

    internal static bool ClassifyStackProbe(IReadOnlyList<Instruction> fn, out ulong tailTarget)
    {
        tailTarget = 0;
        if (fn.Count is < 4 or > 40) return false;
        var hasProbeMask = false;
        var hasPageTouch = false;
        ulong jmpTarget = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.SegmentPrefix == Iced.Intel.Register.GS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && (long)ins.MemoryDisplacement64 == 0x10)
                return true;
            if (ins.SegmentPrefix == Iced.Intel.Register.FS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && ins.MemoryDisplacement32 is 4 or 8)
                return true;
            if (ins.Mnemonic == Mnemonic.Sub && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.EAX
                && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate16 && ins.GetImmediate(1) == 0x1000
                && fn.Any(i => i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory && i.MemoryBase == Register.EAX))
                hasPageTouch = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.And && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind is Iced.Intel.OpKind.Immediate8 or Iced.Intel.OpKind.Immediate8to32 or Iced.Intel.OpKind.Immediate32
                && ins.GetImmediate(1) is 7 or 0xF)
                hasProbeMask = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Jmp && ins.Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { jmpTarget = ins.NearBranchTarget; break; }
        }
        if (hasPageTouch) return true;
        if (hasProbeMask && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Sbb) && jmpTarget != 0)
        { tailTarget = jmpTarget; return false; }
        return hasProbeMask && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Lea) && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Sbb);
    }

    internal static bool IsWin32CastClass(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CastClassInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CastClassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 40) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var testsArg0 = false;
        var readsDepth = false;
        var checksHierarchy = false;
        var returns = false;
        var callsOrTraps = false;
        foreach (var ins in fn)
        {
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if ((long)ins.MemoryDisplacement32 == 8) readsArg0 = true;
                else if ((long)ins.MemoryDisplacement32 == 0xC) readsArg1 = true;
            }
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register)
                testsArg0 = true;
            if (ins.MemorySize == MemorySize.UInt8 && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement32 >= 0x80)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Cmp && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && ins.MemoryIndexScale == 4 && unchecked((int)ins.MemoryDisplacement32) == -4)
                checksHierarchy = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic is Mnemonic.Call or Mnemonic.Int3) callsOrTraps = true;
        }
        return readsArg0 && readsArg1 && testsArg0 && readsDepth && checksHierarchy && returns && callsOrTraps;
    }

    internal static bool IsWin32IsInstHelper(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x180).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 4
                && fn[^1] is { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch32 or OpKind.NearBranch64 } jmp
                && fn.Take(fn.Count - 1).All(i => i.Mnemonic is Mnemonic.Push or Mnemonic.Pop
                    || (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register)))
            {
                va = jmp.NearBranchTarget;
                continue;
            }
            // Cdecl wrapper passing a trailing false/0 flag:
            // push ebp; mov ebp, esp; push 0; push [ebp+0xC]; push [ebp+8]; call target; add esp, 0xC; pop ebp; ret
            if (TryUnwrapWin32ZeroFlagCallWrapper(fn) is { } wrappedTarget)
            {
                va = wrappedTarget;
                continue;
            }
            return IsWin32IsInstInstructions(fn);
        }
        return false;
    }

    internal static ulong? TryUnwrapWin32ZeroFlagCallWrapper(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count != 9) return null;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Register != Register.EBP) return null;
        if (fn[1].Mnemonic != Mnemonic.Mov || fn[1].Op0Register != Register.EBP || fn[1].Op1Register != Register.ESP) return null;
        if (fn[2].Mnemonic != Mnemonic.Push || fn[2].Op0Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32) || fn[2].GetImmediate(0) != 0) return null;
        if (fn[3].Mnemonic != Mnemonic.Push || fn[3].Op0Kind != OpKind.Memory || fn[3].MemoryBase != Register.EBP || fn[3].MemoryDisplacement32 != 0x0C) return null;
        if (fn[4].Mnemonic != Mnemonic.Push || fn[4].Op0Kind != OpKind.Memory || fn[4].MemoryBase != Register.EBP || fn[4].MemoryDisplacement32 != 0x08) return null;
        if (fn[5].Mnemonic != Mnemonic.Call || fn[5].Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64) || fn[5].NearBranchTarget == 0) return null;
        if (fn[6].Mnemonic != Mnemonic.Add || fn[6].Op0Register != Register.ESP || fn[6].GetImmediate(1) != 0x0C) return null;
        if (fn[7].Mnemonic != Mnemonic.Pop || fn[7].Op0Register != Register.EBP) return null;
        if (fn[8].Mnemonic != Mnemonic.Ret) return null;
        return fn[5].NearBranchTarget;
    }

    internal static ulong? TryUnwrapZeroArgTailThunk(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count >= 2
            && fn[0] is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } x0
            && x0.Op0Register == x0.Op1Register
            && x0.Op0Register is Register.R8D or Register.R8 or Register.R9D or Register.R9
            && fn[1] is { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 } j1
            && j1.NearBranchTarget != 0)
            return j1.NearBranchTarget;
        return null;
    }

    /// <summary>
    /// Win32 <c>IsInst(object obj, Il2CppClass* klass)</c> helper shape: reads <c>[ebp+8]</c> and
    /// <c>[ebp+0xC]</c>, null-tests <c>obj</c>, reads <c>obj-&gt;klass</c> at offset 0, calls the
    /// assignability helper, tests <c>al</c>, returns, has no <c>int3</c> trap tail, and writes only
    /// to frame slots.
    /// </summary>
    internal static bool IsWin32IsInstInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 14 or > 90) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var testsObj = false;
        var readsObjKlass = false;
        var callsAssignability = false;
        var testsByteResult = false;
        var returns = false;
        var hasTrap = false;
        var objRegs = new HashSet<Register>();
        foreach (var ins in fn)
        {
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if ((long)ins.MemoryDisplacement32 == 8)
                {
                    readsArg0 = true;
                    if (ins.Op0Kind == OpKind.Register) objRegs.Add(ins.Op0Register.GetFullRegister());
                }
                else if ((long)ins.MemoryDisplacement32 == 0xC)
                {
                    readsArg1 = true;
                }
            }
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register)
            {
                if (objRegs.Contains(ins.Op0Register.GetFullRegister())) testsObj = true;
                if (ins.Op0Register == Register.AL) testsByteResult = true;
            }
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0
                && objRegs.Contains(ins.MemoryBase.GetFullRegister()))
                readsObjKlass = true;
            if (ins.Mnemonic == Mnemonic.Call) callsAssignability = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Mnemonic.Int3) hasTrap = true;
        }
        return readsArg0 && readsArg1 && testsObj && readsObjKlass && callsAssignability
            && testsByteResult && returns && !hasTrap && StoresOnlyToFrame(fn);
    }

/// <summary>Whether every memory store in the body targets the frame (stack slots), so the
    /// helper cannot mutate managed state. Pushes are frame stores by construction.</summary>
    private static bool StoresOnlyToFrame(IReadOnlyList<Instruction> fn)
    {
        foreach (var ins in fn)
        {
            // Only actual stores count: cmp/test read their memory operand.
            if (ins.Op0Kind != OpKind.Memory) continue;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movsd
                    or Mnemonic.Movss or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Inc or Mnemonic.Dec
                    or Mnemonic.Add or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor
                    or Mnemonic.Xchg or Mnemonic.Cmpxchg or Mnemonic.Xadd))
                continue;
            if (ins.MemoryIndex != Register.None) return false;
            if (BlockGraph.Normalize(ins.MemoryBase) is not (Register.RSP or Register.RBP)) return false;
        }
        return true;
    }

    /// <summary>
    /// Win64 castclass with hierarchy depth: <c>castclass(obj, klass, depth)</c>. The body reads
    /// <c>[obj]</c> for the object's klass, zero-extends the depth argument in <c>r8w</c>, calls the
    /// assignability routine, and on failure either takes a slow path or reaches a call+int3 throw
    /// tail; it never returns null for a failed cast (that is the IsInst shape) and writes nothing
    /// outside the frame. The byte test at a klass flag offset and the cached-pointer comparison at
    /// <c>[obj+0x10]</c> are the slow-path gate. Argument shape alone (a TypeInfo in rdx) is not
    /// treated as proof; this body shape is.
    /// </summary>
    internal static bool IsCastClassWithDepthInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 20 or > 90) return false;
        var readsObjectClass = false;
        var readsDepth = false;
        var calls = 0;
        var testsResult = false;
        var flagGate = false;
        var cachedPtrCompare = false;
        var throwTail = false;
        var returns = false;
        var returnsNull = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.RCX && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement64 == 0)
                readsObjectClass = true;
            if (ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Register
                && ins.Op1Register == Register.R8W)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RAX)
                testsResult = true;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Memory
                && ins.MemorySize == MemorySize.UInt8 && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement64 is >= 0x120 and <= 0x150
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32
                && ins.GetImmediate(1) == 0x10)
                flagGate = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0x10)
                cachedPtrCompare = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Register == Register.EAX
                && ins.Op1Register == Register.EAX)
                returnsNull = true;
        }
        return readsObjectClass && readsDepth && calls >= 3 && testsResult && flagGate
            && cachedPtrCompare && throwTail && returns && !returnsNull && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Class-initialisation helper that returns the klass: saves <c>rcx</c>, calls the runtime
    /// initialiser, throws through a call+int3 tail when the stored cctor-exception slot at
    /// <c>[klass+0xD8]</c> is set, otherwise returns the saved klass unchanged and writes nothing
    /// outside the frame. The slot check is either a direct <c>cmp [saved+0xD8],0</c> or the
    /// load-and-test form (<c>mov ecx,[saved+0xD8]; test ecx,ecx</c>) whose loaded handle feeds
    /// the throw tail; the test must immediately follow the load so no other value can be the
    /// one tested. Eliding it is the ClassInit contract; the result is the argument.
    /// </summary>
    internal static bool IsClassInitReturnsKlassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 45) return false;
        Register saved = Register.None;
        var calls = 0;
        var exceptionSlotCheck = false;
        var returnsSaved = false;
        var throwTail = false;
        var returns = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (saved == Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Register == Register.RCX
                && BlockGraph.Normalize(ins.Op0Register) is Register.RBX or Register.RBP
                    or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15)
                saved = BlockGraph.Normalize(ins.Op0Register);
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Cmp
                && ins.Op0Kind == OpKind.Memory && BlockGraph.Normalize(ins.MemoryBase) == saved
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0xD8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0)
                exceptionSlotCheck = true;
            if (saved != Register.None && calls >= 1 && i + 1 < fn.Count
                && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op0Register) != saved
                && ins.Op1Kind == OpKind.Memory && BlockGraph.Normalize(ins.MemoryBase) == saved
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0xD8
                && ins.MemorySize.GetSize() is 4 or 8
                && fn[i + 1].Mnemonic == Mnemonic.Test
                && fn[i + 1].Op0Kind == OpKind.Register && fn[i + 1].Op1Kind == OpKind.Register
                && BlockGraph.Normalize(fn[i + 1].Op0Register) == BlockGraph.Normalize(ins.Op0Register)
                && BlockGraph.Normalize(fn[i + 1].Op1Register) == BlockGraph.Normalize(ins.Op0Register))
                exceptionSlotCheck = true;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Register == Register.RAX && ins.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op1Register) == saved)
                returnsSaved = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
        }
        return saved != Register.None && calls >= 2 && exceptionSlotCheck && returnsSaved
            && throwTail && returns && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Bounded struct copy by size (the CRT memcpy shape): <c>dst</c> in rcx (also returned in
    /// rax), <c>src</c> in rdx, byte size in r8 dispatched at 15 through a jump table for the
    /// small cases. Scalar loads/stores stay in the <c>[src/dst+0..15]</c> window, the large-size
    /// path copies only through vector registers on dst/src-derived cursors, and there are no
    /// calls. The emitter still only reconstructs a copy whose constant size and exact struct
    /// type are proven on both sides; anything else declines to named residue.
    /// </summary>
    internal static bool IsStructCopyBySizeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 15 or > 560) return false;
        var returnsDst = false;
        var boundsSize = false;
        var tableJump = false;
        var copies = 0;
        var rets = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RCX)
                returnsDst = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Register == Register.R8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0xF)
                boundsSize = true;
            if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind == OpKind.Register)
                tableJump = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) rets++;
            if (ins.Mnemonic == Mnemonic.Nop) continue; // multi-byte nop carries a dummy memory operand
            for (var op = 0; op < ins.OpCount; op++)
            {
                if (ins.GetOpKind(op) != OpKind.Memory || ins.IsIPRelativeMemoryOperand) continue;
                // Every access is through a dst/src/size-derived register: rcx/rax (dst),
                // rdx (src), r8 (size), r9-r11 (cursors and jump-table bases). A global or
                // frame access other than the frame itself declines.
                var baseReg = BlockGraph.Normalize(ins.MemoryBase);
                var index = BlockGraph.Normalize(ins.MemoryIndex);
                if (baseReg is Register.RSP or Register.RBP) continue;
                if (baseReg is not (Register.RCX or Register.RDX or Register.RAX
                        or Register.R8 or Register.R9 or Register.R10 or Register.R11))
                    return false;
                if (index is not (Register.None or Register.RCX or Register.RDX
                        or Register.R8 or Register.R9 or Register.R11))
                    return false;
                var disp = (long)ins.MemoryDisplacement64;
                var vector = ins.Mnemonic is Mnemonic.Movups or Mnemonic.Movaps
                    or Mnemonic.Movdqu or Mnemonic.Movdqa or Mnemonic.Vmovdqu or Mnemonic.Vmovdqa
                    or Mnemonic.Vmovups or Mnemonic.Vmovaps or Mnemonic.Vmovntdq or Mnemonic.Movntdq;
                if (ins.Mnemonic == Mnemonic.Lea) continue;
                if (index != Register.None)
                {
                    // Jump-table loads and cursor+size tail copies.
                    if ((disp is < -0x100 or > 0x70) && ins.MemoryIndexScale != 4) return false;
                    continue;
                }
                // Scalar accesses are the bounded small-size cases (window 0..15); the
                // large-size path copies through vector registers at wider displacements.
                if (vector ? disp is < -0x20 or > 0xE0 : disp is < 0 or > 15) return false;
                if (op == 0) copies++;
            }
        }
        return returnsDst && boundsSize && tableJump && copies >= 2 && rets >= 3;
    }

    internal static bool IsWin32CompareExchange(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CompareExchangeInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CompareExchangeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 4 or > 28) return false;
        var hasLockCmpxchg = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Cmpxchg) hasLockCmpxchg = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) hasRet = true;
        }
        return hasLockCmpxchg && hasRet;
    }

    internal static bool IsWin32GetFieldAddress(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x40).Instructions;
            if (fn.Count == 0) return false;
            if (TryUnwrapWin32JumpThunk(fn, out var target)) { va = target; continue; }
            return IsWin32GetFieldAddressInstructions(fn);
        }
        return false;
    }

    private static bool TryUnwrapWin32JumpThunk(IReadOnlyList<Instruction> fn, out ulong target)
    {
        target = 0;
        if (fn.Count <= 2 && fn[0].Mnemonic == Mnemonic.Jmp && fn[0].Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
        { target = fn[0].NearBranchTarget; return true; }
        if (fn.Count >= 4
            && fn[0].Mnemonic == Mnemonic.Push && fn[0].Op0Register == Register.EBP
            && fn[1].Mnemonic == Mnemonic.Mov && fn[1].Op0Register == Register.EBP && fn[1].Op1Register == Register.ESP
            && fn[2].Mnemonic == Mnemonic.Pop && fn[2].Op0Register == Register.EBP
            && fn[3].Mnemonic == Mnemonic.Jmp && fn[3].Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
        { target = fn[3].NearBranchTarget; return true; }
        return false;
    }

    /// <summary>
    /// Exact Win32 <c>il2cpp_codegen_get_field_address(obj, FieldInfo*)</c> body:
    /// reads <c>[ebp+0xC]</c>, adds <c>[field+0xC]</c> to <c>[ebp+8]</c>, reads <c>parent = [field+8]</c>,
    /// computes <c>addr - 8</c>, tests <c>cmp dword ptr [parent+0x14], 0</c>, selects <c>cmovge</c>, and returns.
    /// </summary>
    internal static bool IsWin32GetFieldAddressInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count < 10) return false;
        var readsFieldPtr = false;
        var readsFieldOffset = false;
        var readsParent = false;
        var adjustsValueType = false;
        var checksByvalType = false;
        var hasCmovge = false;
        var hasRet = false;
        var bodyCount = 0;
        foreach (var ins in fn)
        {
            if (++bodyCount > 18) return false;
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0xC)
                readsFieldPtr = true;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.EBP or Register.ESP or Register.None)
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0xC)
                readsFieldOffset = true;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.EBP or Register.ESP or Register.None)
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0x8)
                readsParent = true;
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Register == Register.EAX && ins.Op1Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && unchecked((int)ins.MemoryDisplacement32) == -8)
                adjustsValueType = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.EBP or Register.ESP or Register.None)
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0x14
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0)
                checksByvalType = true;
            if (ins.Mnemonic == Mnemonic.Cmovge && ins.Op0Register == Register.EAX)
                hasCmovge = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf)
            {
                hasRet = true;
                break;
            }
        }
        return readsFieldPtr && readsFieldOffset && readsParent && adjustsValueType && checksByvalType && hasCmovge && hasRet;
    }

    internal static bool IsWin32GetGenericVirtualMethod(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x60).Instructions;
            if (fn.Count == 0) return false;
            if (TryUnwrapWin32JumpThunk(fn, out var target)) { va = target; continue; }
            return IsWin32GetGenericVirtualMethodInstructions(fn);
        }
        return false;
    }

    /// <summary>
    /// Exact Win32 <c>il2cpp_codegen_get_generic_virtual_method(vtable_method, generic_method_info)</c> body:
    /// tests <c>is_inflated</c> bit (<c>test byte ptr [r+0x2F], 2</c>), reads <c>[generic_method_info+0x20]</c>
    /// and <c>[genericMethod+8]</c>, calls one runtime helper, and returns.
    /// </summary>
    internal static bool IsWin32GetGenericVirtualMethodInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count < 10) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var testsInflated = false;
        var readsGenericMethod = false;
        var readsGenericInst = false;
        var calls = 0;
        var hasRet = false;
        var bodyCount = 0;
        foreach (var ins in fn)
        {
            if (++bodyCount > 22) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if (ins.MemoryDisplacement32 == 0x8) readsArg0 = true;
                else if (ins.MemoryDisplacement32 == 0xC) readsArg1 = true;
            }
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Memory
                && ins.MemorySize == MemorySize.UInt8 && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement32 == 0x2F
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 2)
                testsInflated = true;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.EBP or Register.ESP or Register.None)
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0x20)
                readsGenericMethod = true;
            if (ins.Mnemonic == Mnemonic.Push && ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.EBP or Register.ESP or Register.None)
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 == 0x8)
                readsGenericInst = true;
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf)
            {
                hasRet = true;
                break;
            }
        }
        return readsArg0 && readsArg1 && testsInflated && readsGenericMethod && readsGenericInst && calls == 1 && hasRet;
    }

    internal static bool IsWin32StructCopy(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (TryUnwrapWin32JumpThunk(fn, out var target)) { va = target; continue; }
            return IsWin32StructCopyInstructions(fn);
        }
        return false;
    }

    /// <summary>Win32 CRT <c>memcpy(dst, src, size)</c>: saves edi/esi, loads src=[esp+0x10], size=[esp+0x14], dst=[esp+0x0C], no calls, executes <c>rep movsb</c>.</summary>
    internal static bool IsWin32StructCopyInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count < 8) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Register != Register.EDI) return false;
        if (fn[1].Mnemonic != Mnemonic.Push || fn[1].Op0Register != Register.ESI) return false;
        var hasDst = false;
        var hasSrc = false;
        var hasSize = false;
        var hasRepMovsb = false;
        for (var i = 2; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.ESP && ins.MemoryIndex == Register.None)
            {
                if (ins.Op0Register == Register.EDI && ins.MemoryDisplacement32 == 0x0C) hasDst = true;
                else if (ins.Op0Register == Register.ESI && ins.MemoryDisplacement32 == 0x10) hasSrc = true;
                else if (ins.Op0Register == Register.ECX && ins.MemoryDisplacement32 == 0x14) hasSize = true;
            }
            if (ins.HasRepPrefix && ins.Mnemonic == Mnemonic.Movsb)
                hasRepMovsb = true;
        }
        return hasDst && hasSrc && hasSize && hasRepMovsb;
    }

    internal static bool IsWin32WriteField(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        if (fn.Count is < 10 or > 16) return false;
        var calls = 0;
        ulong firstTarget = 0, secondTarget = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Call && ins.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
            {
                calls++;
                if (calls == 1) firstTarget = ins.NearBranchTarget;
                else if (calls == 2) secondTarget = ins.NearBranchTarget;
                else return false;
            }
            else if (ins.Mnemonic == Mnemonic.Call)
            {
                return false;
            }
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) break;
        }
        return calls == 2 && IsWin32GetFieldAddress(disasm, firstTarget) && IsWin32StructCopy(disasm, secondTarget);
    }

    internal static bool IsWin32RgctxClassInit(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x40).Instructions;
            if (fn.Count == 0) return false;
            if (TryUnwrapWin32JumpThunk(fn, out var target)) { va = target; continue; }
            return IsWin32RgctxClassInitInstructions(fn);
        }
        return false;
    }

    /// <summary>
    /// Exact Win32 <c>rgctx_data[index]</c> class-init accessor body:
    /// <c>push ebp; mov ebp, esp; mov ecx, [ebp+0xC]; mov eax, [ebp+0x8]; mov eax, [eax+ecx*4];
    /// test byte ptr [eax+flag], 1; jne done; push eax; call ClassInit; add esp, 4; pop ebp; ret</c>.
    /// </summary>
    internal static bool IsWin32RgctxClassInitInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 16) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Register != Register.EBP) return false;
        if (fn[1].Mnemonic != Mnemonic.Mov || fn[1].Op0Register != Register.EBP || fn[1].Op1Register != Register.ESP) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var readsScaledEntry = false;
        var testsFlagBit = false;
        var hasJneToRet = false;
        var calls = 0;
        var hasRet = false;
        var retIp = 0UL;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) { hasRet = true; retIp = ins.IP; break; }
            if (ins.Mnemonic == Mnemonic.Call) calls++;
        }
        if (!hasRet || calls != 1) return false;
        foreach (var ins in fn)
        {
            if (ins.IP >= retIp) break;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if (ins.MemoryDisplacement32 == 0x8) readsArg0 = true;
                else if (ins.MemoryDisplacement32 == 0xC) readsArg1 = true;
            }
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.EAX
                && ins.Op1Kind == OpKind.Memory && ins.MemoryBase != Register.None
                && ins.MemoryIndex != Register.None && ins.MemoryIndexScale == 4
                && ins.MemoryDisplacement32 == 0)
                readsScaledEntry = true;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase == Register.EAX && ins.MemoryIndex == Register.None
                && ins.MemorySize == MemorySize.UInt8
                && ins.MemoryDisplacement32 is >= 0xB0 and <= 0xD0
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 1)
                testsFlagBit = true;
            if (ins.Mnemonic == Mnemonic.Jne && ins.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64
                && ins.NearBranchTarget > ins.IP && ins.NearBranchTarget < retIp)
                hasJneToRet = true;
        }
        return readsArg0 && readsArg1 && readsScaledEntry && testsFlagBit && hasJneToRet;
    }

}
