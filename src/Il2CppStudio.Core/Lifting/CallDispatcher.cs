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

    /// <summary>Metadata index of the calling method currently being lifted, or -1.</summary>
    public int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Emits the call. Returns true when the call never returns (throw), terminating the block.</summary>
    public bool Handle(EmitContext ctx, in Instruction ins, Func<Register, long, Expr?> memoryBase, bool resultNullTested = false,
        bool? returnValueUsed = null, ValueKind? expectedReturnKind = null)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
        {
            var target = ins.NearBranchTarget;
            if (sym.Map.SymbolAt(target) is not null)
            {
                var candidates = sym.Map.CandidatesAt(target);
                NativeSymbol? exact = null;
                var exactSpec = -1;
                if (candidates.Count > 1)
                {
                    for (var pos = 0; pos <= 3 && exact is null; pos++)
                    {
                        if (ArgumentLocations.TryReadHelperArg(regs, pos, out var arg)
                            && arg is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: Registration.MetadataUsageKind.MethodRef } u }
                            && (uint)u.Index < (uint)sym.Registration.MethodSpecs.Count)
                        {
                            var specMethodIdx = sym.Registration.MethodSpecs[u.Index].MethodDefinitionIndex;
                            var match = candidates.FirstOrDefault(c => c.MethodIndex == specMethodIdx);
                            if (match is not null)
                            {
                                var sh = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module, match.MethodIndex, u.Index);
                                if (pos == sh.FirstParameterPosition + sh.Parameters.Count)
                                {
                                    exact = match;
                                    exactSpec = u.Index;
                                }
                            }
                        }
                    }
                }
                if (exact is not null && emitter.Emit(ctx, exact.MethodIndex, exactSpec, null)) return false;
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
            return HandleUnknown(ctx, target, ins.IP, resultNullTested);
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

        EmitNative(ctx, $"indirect@{ins.IP - sym.Registration.Reader.ImageBase:X}");
        return false;
    }

    private bool HandleUnknown(EmitContext ctx, ulong target, ulong ip, bool resultNullTested)
    {
        if (ArgumentLocations.Abi == NativeAbi.Win32 && helperMap is not null
            && helperMap.KindOf(target) is Runtime.RuntimeHelperKind.VirtSlotCall or Runtime.RuntimeHelperKind.IfaceSlotCall)
        {
            var hk = helperMap.KindOf(target);
            if (ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var slotLong })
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
        EmitNative(ctx, name);
        return false;
    }

    /// <summary>long CallNative(name, a0, a1, a2, a3) → RAX.</summary>
    private void EmitNative(EmitContext ctx, string name)
    {
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        for (var i = 0; i < 4; i++)
        {
            if (ArgumentLocations.TryReadHelperArg(regs, i, out var e) && !e.IsMarker) Expr.EmitAs(ctx, e, ctx.Module.CorLibTypeFactory.Int64);
            else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
        }
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        regs.ClobberVolatiles(CallEmitter.Volatile);
        var result = regs.NewLocal(ctx.Module.CorLibTypeFactory.Int64);
        ctx.IL.Add(CilOpCodes.Stloc, result);
        regs.Set(Register.RAX, new LocalExpr(result));
    }

    private void Report(string code, string message, ulong ip)
    {
        Unresolved++;
        sink.Report(DiagnosticSeverity.Debug, DiagnosticCategory.Lifting, code, message, loc(ip));
    }
}
