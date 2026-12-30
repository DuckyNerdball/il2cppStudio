using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class CallDispatcher
{
    private readonly Dictionary<ulong, (long Offset, int Size)?> _sharedSetterCache = new();

    /// <summary>
    /// Whole-program optimization folds a reference-field store (the store
    /// plus its collector marking) together with property setters whose
    /// bodies are exactly that store. The retained metadata name can then
    /// belong to a property of an unrelated class, while the receiver at
    /// this site proves a different declaring type. When no candidate can
    /// be called on the proven receiver and the body itself proves to be
    /// the single store of the second argument into a field of the first
    /// (marking reads after it are the barrier the managed store implies),
    /// the store is what was written — emit it against the receiver's own
    /// field at that offset instead of naming another class's setter.
    /// Anything weaker declines to the ordinary candidate choice.
    /// </summary>
    private bool TryEmitSharedSetter(EmitContext ctx, ulong target, IReadOnlyList<NativeSymbol> candidates)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || candidates.Count == 0
            || EnvSwitches.IsOn(EnvSwitches.NoSharedSetter))
            return false;
        var receiver = ArgumentLocations.ReadHelperArg(regs, 0);
        var value = ArgumentLocations.ReadHelperArg(regs, 1);
        if (receiver is null or ConstExpr or FloatExpr or MarkerExpr or NativeExpr
            || receiver.Kind != ValueKind.Ref || receiver.Type is not { } receiverType
            || receiverType.FullName == "System.Object"
            || value is null or MarkerExpr or NativeExpr)
            return false;
        var receiverTd = emitter.Mem.TypeDefOf(receiverType);
        if (receiverTd < 0
            || (uint)receiverTd >= (uint)sym.Metadata.TypeDefinitions.Length
            || sym.Metadata.TypeDefinitions[receiverTd].IsValueType)
            return false;
        foreach (var candidate in candidates)
        {
            var methodIndex = candidate.MethodIndex >= 0 ? candidate.MethodIndex
                : candidate.MethodSpecIndex >= 0
                    && (uint)candidate.MethodSpecIndex < (uint)sym.Registration.MethodSpecs.Count
                    ? sym.Registration.MethodSpecs[candidate.MethodSpecIndex].MethodDefinitionIndex
                    : -1;
            if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length) return false;
            var method = sym.Metadata.Methods[methodIndex];
            // A static candidate could take the receiver as a plain
            // argument, and any arity but one is not this shape.
            if ((method.Flags & 0x0010) != 0 || method.ParameterCount != 1) return false;
            var declaringTd = method.DeclaringType;
            if (declaringTd == receiverTd
                || emitter.Mem.IsStrictDerivedFrom(receiverTd, declaringTd))
                return false;
        }
        if (!_sharedSetterCache.TryGetValue(target, out var proven))
        {
            proven = ProveSharedSetterBody(target);
            _sharedSetterCache[target] = proven;
        }
        if (proven is not { } store) return false;
        // The receiver's own field must sit at the proven offset; without
        // it the store has no honest managed spelling here.
        if (emitter.Mem.FindInstanceFieldType(receiverTd, store.Offset, receiverType) is null)
            return false;
        if (!emitter.Mem.Store(ctx, receiver, null, 1, store.Offset, store.Size, value))
            return false;
        Diagnostics.ShapeCounters.Hit("shared-setter:emitted");
        regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
        return true;
    }

    private (long Offset, int Size)? ProveSharedSetterBody(ulong target)
    {
        var reader = sym.Registration.Reader;
        if (reader.PointerSize != 8) return null;
        var (start, end) = sym.Map.GetFunctionBounds(target, 0x400);
        if (end <= start || end - start > 0x400) return null;
        var mem = reader.SliceMemory(start, (int)(end - start));
        if (mem.IsEmpty) return null;
        var fn = Disassembly.X64Disassembler.DisassembleBytes(mem, start, reader.ImageBase, 64);
        if (fn.Truncated) return null;
        return ProveSharedSetter(fn.Instructions);
    }

    /// <summary>
    /// Body proof for the shared field store: exactly one memory store,
    /// of the second argument register (at any width) into
    /// <c>[first + offset]</c> past the object header, reached without a
    /// preceding branch or call, and nothing after it but register
    /// arithmetic, memory reads, branches within the body and returns —
    /// the collector-marking tail. A second store, a call, a store of
    /// anything else, or a branch that could skip the store declines.
    /// </summary>
    internal static (long Offset, int Size)? ProveSharedSetter(IReadOnlyList<Instruction> instructions)
    {
        if (instructions.Count is 0 or > 64) return null;
        var factory = new InstructionInfoFactory();
        (long Offset, int Size)? store = null;
        var sawReturn = false;
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (ins.IsInvalid) return null;
            switch (ins.FlowControl)
            {
                case FlowControl.Return:
                    sawReturn = true;
                    continue;
                case FlowControl.ConditionalBranch:
                    // A branch before the store could skip it.
                    if (store is null) return null;
                    continue;
                case FlowControl.UnconditionalBranch:
                    if (store is null) return null;
                    continue;
                case FlowControl.Next:
                    break;
                default:
                    return null;
            }
            // If RCX or RDX is overwritten before the store (e.g. `xor edx, edx; mov [rcx+0x18], rdx`),
            // this is a zeroing/recomputing helper rather than storing the second argument into the first.
            if (store is null && WritesRcxOrRdx(factory, ins))
                return null;
            // A memory destination is a write unless the mnemonic only
            // reads it (compare/test/address/prefetch). The one write
            // allowed is the proven store itself.
            if (ins.HasLockPrefix) return null;
            if (ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase is not (Register.RSP or Register.RBP)
                && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Lea
                    or Mnemonic.Prefetch or Mnemonic.Prefetchw or Mnemonic.Prefetcht0
                    or Mnemonic.Prefetcht1 or Mnemonic.Prefetcht2 or Mnemonic.Prefetchnta))
            {
                if (store is not null) return null;
                if (ins.Mnemonic != Mnemonic.Mov
                    || ins.Op0Kind != OpKind.Memory
                    || ins.MemoryBase != Register.RCX
                    || ins.MemoryIndex != Register.None
                    || ins.SegmentPrefix != Register.None
                    || ins.Op1Kind != OpKind.Register
                    || ins.Op1Register.GetFullRegister() != Register.RDX
                    || (long)ins.MemoryDisplacement64 < 16
                    || ins.MemorySize is not (MemorySize.UInt8 or MemorySize.UInt16
                        or MemorySize.UInt32 or MemorySize.UInt64))
                    return null;
                store = ((long)ins.MemoryDisplacement64, ins.MemorySize switch
                {
                    MemorySize.UInt8 => 1,
                    MemorySize.UInt16 => 2,
                    MemorySize.UInt32 => 4,
                    _ => 8,
                });
            }
        }
        return sawReturn ? store : null;
    }

    private static bool WritesRcxOrRdx(InstructionInfoFactory factory, in Instruction ins)
    {
        if (ins.Op0Kind == OpKind.Register
            && ins.Op0Register.GetFullRegister() is Register.RCX or Register.RDX
            && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
            return true;
        foreach (var reg in factory.GetInfo(ins).GetUsedRegisters())
        {
            if (reg.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                && reg.Register.GetFullRegister() is Register.RCX or Register.RDX)
                return true;
        }
        return false;
    }
}
