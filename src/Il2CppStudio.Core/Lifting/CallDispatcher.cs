using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Classifies each native <c>call</c>: metadata method (direct or generic instance), runtime plumbing to elide
/// (class/metadata initialization helpers taking an Il2CppClass*/MethodInfo* marker), vtable dispatch, or an
/// unresolved native function (emitted as <c>NativeIntrinsics.CallNative</c> and reported with its RVA).
/// </summary>
public sealed class CallDispatcher(NativeSymbolizer sym, CallEmitter emitter, RegisterTracker regs, IDiagnosticSink sink, Func<ulong, DiagnosticLocation> loc,
    Runtime.RuntimeHelperEmitter? helpers = null, Runtime.RuntimeHelperMap? helperMap = null)
{
    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    /// <summary>True while lifting an instance constructor (calls on `this` then prefer base constructors under ICF).</summary>
    public bool InConstructor { get; init; }

    /// <summary>
    /// Maps the address of an indirect native call to the metadata method holding the <c>[DllImport]</c> declaration
    /// whose marshalling stub was inlined there, or -1.
    /// </summary>
    public Func<ulong, int>? InlinedImport { get; init; }

    /// <summary>
    /// True for a callee whose only product is a pointer the caller no longer reads: the marshalling resolver of a
    /// P/Invoke stub that was inlined into this body, whose native call is now the recovered declaration's call.
    /// </summary>
    public Func<ulong, bool>? ElidedCall { get; init; }

    /// <summary>Metadata index of the calling method currently being lifted, or -1.</summary>
    public int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Emits the call. Returns true when the call never returns (throw), terminating the block.</summary>
    public bool Handle(EmitContext ctx, in Instruction ins, Func<Register, long, Expr?> memoryBase, bool resultNullTested = false,
        bool? returnValueUsed = null, ValueKind? expectedReturnKind = null, ValueKind? tailFloatKind = null)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
        {
            var target = ResolveThunkChain(ins.NearBranchTarget);
            if (ElidedCall?.Invoke(target) == true) { Elided++; return false; }
            if (sym.Map.SymbolAt(target) is { } primary)
            {
                var candidates = sym.Map.CandidatesAt(target);
                // Generic bodies can fold across declaring types. The address map retains only one display symbol
                // for those bodies, but the hidden MethodInfo argument identifies the exact managed instantiation.
                for (var pos = 0; pos <= 3; pos++)
                {
                    if (!ArgumentLocations.TryReadHelperArg(regs, pos, out var arg)
                        || arg is not MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: Registration.MetadataUsageKind.MethodRef } usage }
                        || (uint)usage.Index >= (uint)sym.Registration.MethodSpecs.Count)
                        continue;
                    var methodIndex = sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex;
                    if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length)
                        continue;
                    var exactBody = sym.Map.GetMethodSpecVa(usage.Index) == target;
                    var existingCandidate = candidates.Count > 1 && candidates.Any(c => c.MethodIndex == methodIndex);
                    if (!exactBody && !existingCandidate && (primary.MethodSpecIndex < 0
                        || !MatchesGenericBody(methodIndex, usage.Index, target))) continue;
                    var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module, methodIndex, usage.Index);
                    if (pos == shape.FirstParameterPosition + shape.Parameters.Count
                        && (existingCandidate || HasCompatibleReceiver(shape)
                            || exactBody && ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition) is StackAddrPlaceholder)
                        && emitter.Emit(ctx, methodIndex, usage.Index, null)) return false;
                }
                var recv = ArgumentLocations.Abi == NativeAbi.Win32 ? emitter.Win32ThisCandidate() : regs.Get(ArgumentLocations.IntArg(0));
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: emitter.CurrentTypeDef,
                    CallerMethodIndex: CurrentMethodIndex,
                    ReturnValueUsed: returnValueUsed,
                    ExpectedReturnKind: expectedReturnKind,
                    CrossCallerProfile: helperMap?.IcfProfile);
                var s = IcfResolver.Choose(candidates, emitter.ReceiverTypeDef(), sym.Metadata, sym.Registration, sym.Names, ctx.InfoLog,
                    receiverIsNewObject: recv is NewObjExpr { IsMaterialized: false }
                                         || InConstructor && recv is ArgExpr { Parameter.Index: -1 },
                    receiverType: emitter.ReceiverType(), stubs: emitter.Stubs, module: emitter.Module,
                    context: icfCtx);
                if (emitter.Emit(ctx, s.MethodIndex, s.MethodSpecIndex, null)) return false;
            }
            return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind);
        }

        if (ins.Op0Kind == OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None)
        {
            var baseExpr = memoryBase(ins.MemoryBase, ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                ? unchecked((int)ins.MemoryDisplacement32)
                : (long)ins.MemoryDisplacement64);
            if (baseExpr is MarkerExpr { Marker: MarkerKind.Klass } klass && klass.Base is { } obj)
            {
                var disp = ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                    ? unchecked((int)ins.MemoryDisplacement32)
                    : (long)ins.MemoryDisplacement64;
                var vtOff = emitter.Mem.VTableOffset;
                var vtSize = emitter.Mem.VTableEntrySize;
                if (disp >= vtOff && (disp - vtOff) % vtSize == 0)
                {
                    var slot = (int)((disp - vtOff) / vtSize);
                    var td = klass.Index;
                    if (VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, obj)) return false;
                    Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {slot} of {sym.Names.TypeDefName(td, true)} could not be resolved.", ins.IP);
                }
            }
            else if (baseExpr is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } ifaceObj, Usage: { Kind: Registration.MetadataUsageKind.MethodDef } u } ifaceEntry && (long)ins.MemoryDisplacement64 == 0)
            {
                var td = ifaceEntry.Index;
                var slot = u.Index;
                if ((uint)td < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var def = sym.Metadata.TypeDefinitions[td];
                    if (slot < def.MethodCount && emitter.Emit(ctx, def.MethodStart + (int)slot, -1, ifaceObj)) return false;
                }
            }
            else Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through [{ins.MemoryBase}+0x{ins.MemoryDisplacement64:X}] (interface/delegate dispatch).", ins.IP);
        }
        else if (ins.Op0Kind == OpKind.Register && regs.Get(ins.Op0Register) is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } regObj } vt)
        {
            if (vt.Usage is { Kind: Registration.MetadataUsageKind.MethodDef } iu)
            {
                var td = vt.Index;
                var slot = iu.Index;
                if ((uint)td < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var def = sym.Metadata.TypeDefinitions[td];
                    if ((uint)slot < def.MethodCount && emitter.Emit(ctx, def.MethodStart + slot, -1, regObj)) return false;
                }
            }
            else
            {
                var td = vt.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } tu ? tu.Index : emitter.Mem.TypeDefOf(regObj.Type);
                if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, vt.Index, sym.Registration, sym.Names) is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, regObj))
                    return false;
                Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {vt.Index} of {(td >= 0 ? sym.Names.TypeDefName(td, true) : regObj.Type?.FullName ?? "?")} could not be resolved.", ins.IP);
            }
        }
        else if (ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
        {
            Report(DiagnosticCodes.UnresolvedCall, $"Call through import/function pointer at RVA 0x{ins.IPRelativeMemoryAddress - sym.Registration.Reader.ImageBase:X}.", ins.IP);
        }
        else Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through register {ins.Op0Register}.", ins.IP);

        // Last chance before the native call: the address may be the marshalling stub of a P/Invoke declaration that
        // the compiler inlined here. The reader proves the sequence (frame-built PInvokeArguments, the resolver call,
        // the cached store and the native call) and the recovered declaration is then the call the source had.
        if (InlinedImport?.Invoke(ins.IP) is >= 0 and var importMethod && emitter.Emit(ctx, importMethod, -1, null))
            return false;

        EmitNative(ctx, $"indirect@{ins.IP - sym.Registration.Reader.ImageBase:X}", tailFloatKind);
        return false;
    }

    private bool MatchesGenericBody(int methodIndex, int specIndex, ulong target)
    {
        var va = sym.Map.GetMethodSpecVa(specIndex);
        if (va != 0) return va == target;
        // Some closed instantiations have no function-table entry of their own. Verify that the method's
        // registered shared body is at this address before treating the hidden argument as the call target.
        return sym.Map.TryGetGenericDonor(methodIndex, out var sharedVa, out _) && sharedVa == target;
    }

    private bool HasCompatibleReceiver(MethodShape shape)
    {
        if (shape.IsStatic) return true;
        var receiver = ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition);
        var receiverType = receiver is AddressExpr addr ? addr.Target.Type : receiver.Type;
        var receiverDef = emitter.Mem.TypeDefOf(receiverType);
        var declaringDef = sym.Metadata.Methods[shape.MethodIndex].DeclaringType;
        return receiverDef == declaringDef || emitter.Mem.IsStrictDerivedFrom(receiverDef, declaringDef);
    }

    /// <summary>
    /// A <c>jmp</c>-only thunk (adjustor thunk, ICF stub, generic-share wrapper) hides the real callee: the call target
    /// itself has no metadata method, its implementation does. Resolve the chain before deciding the call is native.
    /// </summary>
    private ulong ResolveThunkChain(ulong target)
    {
        if (sym.Map.SymbolAt(target) is not null) return target;
        var impl = Runtime.RuntimeHelperAnchors.ResolveImplementation(sym.Registration.Reader, target);
        return impl != target && sym.Map.SymbolAt(impl) is not null ? impl : target;
    }

    private bool HandleUnknown(EmitContext ctx, ulong target, ulong ip, bool resultNullTested, ValueKind? tailFloatKind)
    {
        if (helperMap?.InterfaceTailArity(target) is >= 0 and var arity && TryEmitInterfaceTailCall(ctx, arity))
            return false;
        if (helperMap is not null
            && helperMap.KindOf(target) is Runtime.RuntimeHelperKind.IfaceSlotTailCall or Runtime.RuntimeHelperKind.VirtSlotCall
                or Runtime.RuntimeHelperKind.IfaceSlotCall)
        {
            var hk = helperMap.KindOf(target);
            if (hk == Runtime.RuntimeHelperKind.IfaceSlotTailCall)
            {
                // The helper tail-jumps to the implementation, so the caller's registers still hold the member's own
                // arguments: only a 0-parameter member can be re-emitted without reading arguments that are not there.
                if (ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var tailSlotLong }
                    && ArgumentLocations.ReadHelperArg(regs, 1) is MarkerExpr { Marker: MarkerKind.TypeInfo } tailIface
                    && (uint)tailIface.Index < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var tailDef = sym.Metadata.TypeDefinitions[tailIface.Index];
                    var tailSlot = (int)tailSlotLong;
                    // A literal receiver is a value the lifter lost (a null constant, typically): dispatching on it would
                    // print a call on `default(T)` instead of the honest native call.
                    var tailReceiver = ArgumentLocations.ReadHelperArg(regs, 2);
                    if ((uint)tailSlot < (uint)tailDef.MethodCount
                        && sym.Metadata.Methods[tailDef.MethodStart + tailSlot] is { ParameterCount: 0 }
                        && tailReceiver is not (ConstExpr or FloatExpr)
                        && emitter.Emit(ctx, tailDef.MethodStart + tailSlot, -1, tailReceiver)) return false;
                }
            }
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var slotLong })
            {
                var slot = (int)slotLong;
                if (hk == Runtime.RuntimeHelperKind.VirtSlotCall)
                {
                    var obj = ArgumentLocations.ReadHelperArg(regs, 1);
                    var td = emitter.Mem.TypeDefOf(obj.Type);
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } vt)
                    {
                        regs.RspDelta -= 4;
                        try { if (emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, obj)) return false; }
                        finally { regs.RspDelta += 4; }
                    }
                }
                else
                {
                    var iface = ArgumentLocations.ReadHelperArg(regs, 1);
                    var obj = ArgumentLocations.ReadHelperArg(regs, 2);
                    if (iface is MarkerExpr { Marker: MarkerKind.TypeInfo } im && (uint)im.Index < (uint)sym.Metadata.TypeDefinitions.Length)
                    {
                        var def = sym.Metadata.TypeDefinitions[im.Index];
                        if ((uint)slot < def.MethodCount)
                        {
                            regs.RspDelta -= 8;
                            try { if (emitter.Emit(ctx, def.MethodStart + slot, -1, obj)) return false; }
                            finally { regs.RspDelta += 8; }
                        }
                    }
                }
            }
        }
        switch (helpers?.Emit(ctx, target, resultNullTested))
        {
            case Runtime.HelperOutcome.Handled: Elided++; return false;
            case Runtime.HelperOutcome.Terminated: return true;
        }
        // Known CRT math imports/thunks must run before runtime-metadata marker heuristics: eliding an inline
        // class-init guard before a math call can leave TypeInfo in RCX when entering modf/floor/ceil.
        var name = helperMap?.ExportNames.GetValueOrDefault(target);
        if (name is not null)
        {
            if (Runtime.CrtMath.TryEmitModF(name, ctx, regs, emitter.Mem, emitter.Slots, ctx.Module.CorLibTypeFactory))
                return false;
            if (Runtime.CrtMath.TryEmitWin32Shift64(name, ctx, regs, ctx.Module.CorLibTypeFactory))
                return false;
            var win32Abi = helperMap?.Win32MathAbis.GetValueOrDefault(target, Runtime.Win32MathAbi.StackToSt0) ?? Runtime.Win32MathAbi.StackToSt0;
            if (Runtime.CrtMath.Build(name, regs, ctx.Module.CorLibTypeFactory, win32Abi) is { } math)
            {
                var resultType = math.Type ?? (math.Kind == ValueKind.R4 ? ctx.Module.CorLibTypeFactory.Single : ctx.Module.CorLibTypeFactory.Double);
                var result = regs.NewLocal(resultType);
                math.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, result);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                var resExpr = new LocalExpr(result);
                if (name == "__dtol3")
                {
                    regs.Set(Register.RAX, resExpr);
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (name == "_ftol2")
                {
                    regs.Set(Register.RAX, resExpr);
                }
                else if (name == "_ftol2_64")
                {
                    regs.Set(Register.RAX, new ConvExpr(resExpr, ctx.Module.CorLibTypeFactory.Int32));
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr_Un, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (ArgumentLocations.Abi == NativeAbi.Win32 && win32Abi != Runtime.Win32MathAbi.XmmToXmm)
                {
                    regs.Clobber(Register.ST1);
                    regs.Set(Register.ST0, resExpr);
                }
                else
                {
                    regs.Set(Register.XMM0, resExpr);
                }
                return false;
            }
        }
        // Legacy heuristic (no helper map available): a call taking a runtime-metadata marker is treated as
        // metadata/class initialization. With a helper map this is NOT applied: it would also swallow object_new.
        if (helpers is null && ArgumentLocations.TryReadHelperArg(regs, 0, out var rcx) && rcx is MarkerExpr { Marker: MarkerKind.TypeInfo or MarkerKind.StaticFields or MarkerKind.MethodInfo or MarkerKind.Il2CppType })
        {
            Elided++;
            regs.ClobberVolatiles(CallEmitter.Volatile);
            return false;
        }
        if (ArgumentLocations.TryReadHelperArg(regs, 0, out var a0) && a0 is MarkerExpr { Marker: MarkerKind.TypeInfo })
        {
            Elided++;
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, a0);
            return false;
        }
        if (ArgumentLocations.TryReadHelperArg(regs, 1, out var a1) && a1 is MarkerExpr { Marker: MarkerKind.ElementClass })
        {
            Elided++;
            var a0Keep = ArgumentLocations.ReadHelperArg(regs, 0);
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, a0Keep);
            return false;
        }
        name ??= $"sub_{target - sym.Registration.Reader.ImageBase:X}";
        Report(DiagnosticCodes.UnresolvedCall, $"Call to {name} (no metadata method; runtime helper or inlined-function thunk).", ip);
        EmitNative(ctx, name, tailFloatKind);
        return false;
    }

    private bool TryEmitInterfaceTailCall(EmitContext ctx, int arity)
    {
        if (ArgumentLocations.ReadHelperArg(regs, 0) is not ConstExpr { Value: >= 0 and <= ushort.MaxValue and var slot }
            || ArgumentLocations.ReadHelperArg(regs, 1) is not MarkerExpr { Marker: MarkerKind.TypeInfo } iface
            || (uint)iface.Index >= (uint)sym.Metadata.TypeDefinitions.Length
            || (sym.Metadata.TypeDefinitions[iface.Index].Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0)
            return false;

        var receiver = ArgumentLocations.ReadHelperArg(regs, 2);
        if (receiver.Kind != ValueKind.Ref || receiver is NativeExpr
            || VTableResolver.Resolve(sym.Metadata, iface.Index, (int)slot, sym.Registration, sym.Names) is not
                { MethodIndex: >= 0 and var methodIndex, SpecIndex: < 0 })
            return false;
        var method = sym.Metadata.Methods[methodIndex];
        if (method.DeclaringType != iface.Index || method.GenericContainerIndex >= 0 || method.ParameterCount != arity)
            return false;
        var interfaceType = iface.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } usage
            ? emitter.Stubs.ToSig(emitter.Module, usage.Index) as GenericInstanceTypeSignature
            : null;
        if (sym.Metadata.TypeDefinitions[iface.Index].GenericContainerIndex >= 0
            && (interfaceType is null || emitter.Mem.TypeDefOf(interfaceType) != iface.Index
                || interfaceType.TypeArguments.Any(t => t is GenericParameterSignature)))
            return false;

        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1, classArgsOverride: interfaceType?.TypeArguments.ToArray());
        if (shape.IsStatic || shape.HasReturnBuffer || shape.ReturnType is ByReferenceTypeSignature or GenericParameterSignature)
            return false;
        if (arity == 0) return emitter.Emit(ctx, methodIndex, -1, receiver, interfaceType, null);

        if (shape.ReturnType.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void
            || shape.Parameters[0] is ByReferenceTypeSignature or GenericParameterSignature
            || !ArgumentLocations.TryReadHelperArg(regs, 3, out var value) || value is MarkerExpr or NativeExpr)
            return false;
        var kind = Expr.KindOf(shape.Parameters[0]);
        var matchesArgument = kind switch
        {
            ValueKind.Ref => value.Kind == ValueKind.Ref || value is ConstExpr { Value: 0 },
            ValueKind.I4 or ValueKind.I8 => value.Kind is ValueKind.I4 or ValueKind.I8,
            _ => false,
        };
        return matchesArgument && emitter.Emit(ctx, methodIndex, -1, receiver, interfaceType, value);
    }

    /// <summary>Records the unresolved call and preserves its observed return class.</summary>
    private void EmitNative(EmitContext ctx, string name, ValueKind? tailFloatKind)
    {
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        for (var i = 0; i < 4; i++)
        {
            if (!ArgumentLocations.TryReadHelperArg(regs, i, out var e))
            {
                ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
                continue;
            }
            // A marker is a runtime metadata token (TypeInfo / MethodInfo / vtable entry …), not a value: pass its name
            // through Asm so the token stays visible instead of collapsing into a `0L` that reads like a real zero.
            if (e is MarkerExpr marker)
            {
                ctx.IL.Add(CilOpCodes.Ldstr, marker.Describe());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Asm);
                continue;
            }
            Expr.EmitAs(ctx, e, ctx.Module.CorLibTypeFactory.Int64);
        }
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        regs.ClobberVolatiles(CallEmitter.Volatile);
        var f = ctx.Module.CorLibTypeFactory;
        var resultType = tailFloatKind switch { ValueKind.R4 => f.Single, ValueKind.R8 => f.Double, _ => f.Int64 };
        if (tailFloatKind is not null)
        {
            ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(f.Int64));
            ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([resultType])));
        }
        var result = regs.NewLocal(resultType);
        ctx.IL.Add(CilOpCodes.Stloc, result);
        var resultRegister = tailFloatKind is null ? Register.RAX : ArgumentLocations.Abi == NativeAbi.Win32 ? Register.ST0 : Register.XMM0;
        regs.Set(resultRegister, new LocalExpr(result));
    }

    private void Report(string code, string message, ulong ip)
    {
        Unresolved++;
        sink.Report(DiagnosticSeverity.Debug, DiagnosticCategory.Lifting, code, message, loc(ip));
    }
}
