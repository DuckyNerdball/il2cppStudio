using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private void EmitCallTargetCounted(EmitContext ctx, ulong targetVa, ulong pc)
    {
        var x0Before = _regs.TryGetValue(0, out var before) ? ExprForm(before) : "absent";
        var x1Before = _regs.TryGetValue(1, out var before1) ? ExprForm(before1) : "absent";
        EmitCallTarget(ctx, targetVa, pc);
        if (!_regs.ContainsKey(0))
            Counter($"arm64-call:x0-absent-after:detected={ClassifyNativeHelper(targetVa)}"
                + $":helper={_helpers?.KindOf(targetVa) ?? Runtime.RuntimeHelperKind.Unknown}"
                + $":symbol={(_sym.Map.SymbolAt(targetVa) is null ? "no" : "yes")}"
                + $":x0before={x0Before}:x1before={x1Before}"
                + $":next={NextInsnForms(4)}"
                + $":static={(_shape.IsStatic ? "yes" : "no")}"
                + $":params{Math.Min(_shape.Parameters.Count, 9)}"
                + $":retkind={Expr.KindOf(_shape.ReturnType)}");
    }

    private void EmitCallTarget(EmitContext ctx, ulong targetVa, ulong pc)
    {
        Counter($"arm64-call:direct:symbol{(_sym.Map.SymbolAt(targetVa) is null ? "no" : "yes")}:cands{Math.Min(_sym.Map.CandidatesAt(targetVa).Count, 9)}");
        // Proven runtime-call identity first: an exported helper thunk
        // (or its anchored implementation) names the call, and thunk
        // following below would discard that name. Only the kinds
        // whose managed form is proven by name plus argument shape
        // dispatch here; a decline falls through to every existing
        // path and keeps the visible residue.
        var directName = _helpers?.ExportNames.GetValueOrDefault(targetVa)
            ?? _symbolNames?.GetValueOrDefault(targetVa);
        var identityName = directName
            ?? WrapperAnchoredName(targetVa)
            ?? StringWrapperBodyName(targetVa);
        var identityKind = NamedIdentityKind(identityName,
            _helpers?.KindOf(targetVa) ?? Runtime.RuntimeHelperKind.Unknown);
        // Allocation identity only from a direct anchored name: a
        // register-move wrapper tail-calling the allocation
        // implementation may be a class-initialisation or
        // constructor helper whose own role is not allocation, and
        // naming it allocation clobbers the constructor arguments
        // set up around it. Such wrappers keep the existing paths.
        if (identityKind == Runtime.RuntimeHelperKind.ObjectNew && directName is null)
            identityKind = Runtime.RuntimeHelperKind.Unknown;
        if (identityKind != Runtime.RuntimeHelperKind.Unknown
            && TryEmitIdentityHelper(ctx, identityKind))
            return;
        // Thunk following: a proven b-only thunk names its implementation;
        // an adjustor thunk (add x0,x0,#16; b impl) additionally proves
        // the receiver is boxed and the implementation takes the unboxed
        // address. Alias annotation transfers only on successful emission
        // of the implementation identity.
        if (_thunkDepth < 4
            && Arm64NamedCall.DecodeThunk(_sym.Registration.Reader.Slice(targetVa, 24), targetVa) is { } thunk
            && thunk.ImplVa != targetVa)
        {
            if (thunk.ReceiverDelta == 0)
            {
                Counter("arm64-call:direct:thunk-follow");
                _thunkDepth++;
                try { EmitCallTarget(ctx, thunk.ImplVa, pc); }
                finally { _thunkDepth--; }
                return;
            }
            if (TryEmitAdjustorCall(ctx, thunk.ImplVa)) return;
            Counter("arm64-call:direct:adjustor-decline");
        }
        if (_sym.Map.SymbolAt(targetVa) is not null)
        {
            var candidates = _sym.Map.CandidatesAt(targetVa);
            // MethodInfo marker proof at its exact layout position
            // (register or stack slot), for spec and definition usages.
            foreach (var (marker, markerAlloc) in MethodInfoMarkers())
            {
                if (marker.Usage is not { } mu) continue;
                if (mu.Kind == MetadataUsageKind.MethodRef
                    && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count)
                {
                    var spec = _sym.Registration.MethodSpecs[mu.Index];
                    if (MarkerAtLayoutPosition(spec.MethodDefinitionIndex, mu.Index, markerAlloc)
                        && EmitManagedCall(ctx, spec.MethodDefinitionIndex, mu.Index, null)) return;
                }
                else if (mu.Kind == MetadataUsageKind.MethodDef
                    && (uint)mu.Index < (uint)_sym.Metadata.Methods.Length && candidates.Count > 1
                    && candidates.Any(c => c.MethodIndex == mu.Index))
                {
                    if (MarkerAtLayoutPosition(mu.Index, -1, markerAlloc)
                        && EmitManagedCall(ctx, mu.Index, -1, null)) return;
                }
            }
            var x0 = GetRegRaw(0);
            var recvTd = x0 switch
            {
                NewObjExpr n => _mem.TypeDefOf(n.Type),
                AddressExpr a => _mem.TypeDefOf(a.Target.Type),
                _ => _mem.TypeDefOf(x0.Type),
            };
            var recvType = x0 switch
            {
                NewObjExpr n => n.Type,
                AddressExpr a => a.Target.Type,
                _ => x0.Type,
            };
            var fresh = x0 is NewObjExpr { IsMaterialized: false }
                || (_method.Name == ".ctor" && x0 is ArgExpr { Parameter.Index: -1 } or AddressExpr { Target: ThisStructExpr });
            var icfCtx = new IcfCallContext(
                CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                CallerMethodIndex: _shape.MethodIndex,
                ReturnValueUsed: ReturnRegisterUsed(),
                CrossCallerProfile: _icfProfile ?? _helpers?.IcfProfile,
                NativeArguments: NativeIntRegisterEvidence(),
                ReceiverIsFreshAllocation: fresh,
                NativeArgumentsAreIntRegisters: true);
            var s = IcfResolver.Choose(candidates, recvTd, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                receiverIsNewObject: fresh,
                receiverType: recvType, stubs: _stubs, module: _module,
                context: icfCtx);
            Counter($"arm64-call:direct:icf{(s is null ? "decline" : "choose")}:alias{(s?.AliasNote is null ? "no" : "yes")}");
            if (s is not null && EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex, null))
            {
                ctx.RecordAliasNote(s);
                return;
            }
            if (s is not null) Counter("arm64-call:direct:icf-emit-fail");
        }

        // Runtime helpers via anchor map or heuristic argument shape
        if (_helpers is not null)
        {
            var kind = _helpers.KindOf(targetVa);
            if (kind is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.ScopeCleanup)
            {
                Elided++;
                var a0 = GetRegRaw(0);
                Counter($"arm64-helper-elide:{kind}:x0={ExprForm(a0)}");
                if (kind is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.ScopeCleanup
                    || a0 is not MarkerExpr and not StringExpr && a0.Kind != ValueKind.Ref)
                    CounterElideDrop($"helper-{kind}");
                ClobberVolatiles();
                // The initialisation helpers return their descriptor
                // argument; a reference form of it (a string object
                // or a join local holding one) keeps its identity
                // exactly as the marker and literal forms do.
                if (kind is Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit
                    && (a0 is MarkerExpr or StringExpr || a0.Kind == ValueKind.Ref))
                    _regs[0] = a0;
                return;
            }
            if (kind is Runtime.RuntimeHelperKind.ObjectNew or Runtime.RuntimeHelperKind.ArrayNew)
                Counter($"arm64-helper-alloc:{kind}:x0={ExprForm(GetRegRaw(0))}:x1={ExprForm(GetRegRaw(1))}"
                    + $":sig={(GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } hu } ? TypeFormForCounter(_stubs.ToSig(_module, hu.Index)) : "none")}");
            if (kind == Runtime.RuntimeHelperKind.ObjectNew && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } ou } ouExpr && _stubs.ToSig(_module, ou.Index) is { } ot && ot is not SzArrayTypeSignature and not ArrayTypeSignature)
            {
                Elided++;
                ClobberVolatiles();
                var td = ouExpr.Index >= 0 ? _stubs.GetTypeDef(ouExpr.Index) : (_mem.TypeDefOf(ot) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
                _regs[0] = new NewObjExpr(ot, td, new RegisterTracker(_body, _f));
                return;
            }
            if (_helpers.ExportNames.TryGetValue(targetVa, out var exp) && BuildArm64Math(exp) is { } mathExpr)
            {
                var res = NewLocal(mathExpr.Type!);
                mathExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, res);
                ClobberVolatiles();
                _regs[32] = new LocalExpr(res);
                return;
            }
        }
        if (GetRegRaw(0) is AddressExpr { Target: FieldExpr or StaticFieldExpr or ArrayElementExpr } && ClassifyNativeHelper(targetVa) == Arm64HelperKind.WriteBarrier)
        {
            Elided++;
            ClobberVolatiles();
            return;
        }
        var detectedKind = ClassifyNativeHelper(targetVa);
        if (detectedKind == Arm64HelperKind.NoReturn)
        {
            Elided++;
            var ex = GetRegRaw(0);
            if (ex.Kind == ValueKind.Ref && IsExceptionType(ex.Type))
                ex.Emit(ctx);
            else
                ctx.IL.Add(CilOpCodes.Ldnull);
            ClobberVolatiles();
            ctx.IL.Add(CilOpCodes.Throw);
            return;
        }
        if (detectedKind == Arm64HelperKind.Unbox)
        {
            var unboxUsage = (GetRegRaw(1) as MarkerExpr)?.Usage
                ?? ((GetRegRaw(1) as MarkerExpr)?.Base as MarkerExpr)?.Usage
                ?? (_flagRight as MarkerExpr)?.Usage
                ?? ((_flagRight as MarkerExpr)?.Base as MarkerExpr)?.Usage;
            TypeSignature? descriptorSig = unboxUsage is { Kind: MetadataUsageKind.TypeInfo } uu
                && _stubs.ToSig(_module, uu.Index) is { IsValueType: true } sigFromDescriptor
                ? sigFromDescriptor
                : null;
            string? unboxCallForm = null;
            var consumerSig = descriptorSig ?? UnboxReturnConsumerType()
                ?? UnboxCallConsumerType(out unboxCallForm);
            if (consumerSig is not null)
            {
                Elided++;
                Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
                ctx.IL.Add(CilOpCodes.Unbox_Any, consumerSig.ToTypeDefOrRef());
                var unboxedLoc = NewLocal(consumerSig);
                ctx.IL.Add(CilOpCodes.Stloc, unboxedLoc);
                ClobberVolatiles();
                _regs[0] = new AddressExpr(new LocalExpr(unboxedLoc));
                Counter($"arm64-call:unbox-consumer:{(consumerSig == descriptorSig ? "descriptor" : unboxCallForm ?? "return")}");
                return;
            }
            Counter($"arm64-call:unbox-decline:x0{ExprForm(GetRegRaw(0))}"
                + $":x1{ExprForm(GetRegRaw(1))}:next={NextInsnForms(4)}"
                + $":consumer={UnboxConsumerForm()}"
                + $":ret={Expr.KindOf(_shape.ReturnType)}/{_mem.SpecialTypeCategory(_shape.ReturnType)}"
                + $":retsize={(_shape.ReturnType is null ? 0 : _mem.ValueSize(_shape.ReturnType))}");
        }
        // Body-proven allocation identity: the type witness is the
        // descriptor argument; without it the allocation type is unknown
        // and the call stays residue rather than inventing a type.
        if (detectedKind == Arm64HelperKind.ObjectNew)
        {
            Counter($"arm64-objectnew:x0={ExprForm(GetRegRaw(0))}:x1={ExprForm(GetRegRaw(1))}"
                + $":static={(_shape.IsStatic ? "yes" : "no")}:params{Math.Min(_shape.Parameters.Count, 9)}"
                + $":next={NextInsnForms(4)}");
            var allocSig = GetRegRaw(0) is MarkerExpr
                { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } allocUsage }
                ? _stubs.ToSig(_module, allocUsage.Index) : null;
            Counter($"arm64-objectnew-sig:{(allocSig is null ? "none"
                : allocSig is SzArrayTypeSignature or ArrayTypeSignature ? "array"
                : allocSig is GenericParameterSignature ? "typeparam"
                : allocSig.IsValueType ? "value"
                : _mem.SpecialTypeCategory(allocSig))}"
                + $":outcome={(allocSig is null ? "decline-no-sig"
                    : allocSig is SzArrayTypeSignature or ArrayTypeSignature ? "decline-array"
                    : allocSig.IsValueType ? "decline-value" : "pending")}"
                + $":x1={ExprForm(GetRegRaw(1))}");
        }
        if (detectedKind == Arm64HelperKind.ObjectNew
            && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } nu } nuExpr
            && _stubs.ToSig(_module, nu.Index) is { IsValueType: false } newSig
            && newSig is not SzArrayTypeSignature and not ArrayTypeSignature)
        {
            Elided++;
            ClobberVolatiles();
            var td = nuExpr.Index >= 0 ? _stubs.GetTypeDef(nuExpr.Index)
                : (_mem.TypeDefOf(newSig) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
            _regs[0] = new NewObjExpr(newSig, td, new RegisterTracker(_body, _f));
            Counter("arm64-call:direct:body-proven-object-new");
            return;
        }
        // Body-proven cast identity: throwing vs null-returning form was
        // decided by caller guard evidence at seed time; the target type
        // witness is the descriptor argument.
        if (detectedKind is Arm64HelperKind.Cast or Arm64HelperKind.IsInst
            && GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } tu }
            && _stubs.ToSig(_module, tu.Index) is { IsValueType: false } targetSig)
        {
            Elided++;
            Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
            ctx.IL.Add(detectedKind == Arm64HelperKind.Cast ? CilOpCodes.Castclass : CilOpCodes.Isinst,
                targetSig.ToTypeDefOrRef());
            var castLoc = NewLocal(targetSig);
            ctx.IL.Add(CilOpCodes.Stloc, castLoc);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(castLoc);
            Counter($"arm64-call:direct:body-proven-{(detectedKind == Arm64HelperKind.Cast ? "cast" : "isinst")}");
            return;
        }
        // Body-proven null guard: the argument is only tested against
        // zero and the cold leg never returns, so the faithful managed
        // form is the guard itself. An untyped argument declines: the
        // test would need a reinterpretation to express.
        if (detectedKind == Arm64HelperKind.NullCheck)
        {
            var guarded = GetRegRaw(0);
            if (guarded.Kind == ValueKind.Ref && guarded.Type is { IsValueType: false }
                && guarded is not MarkerExpr and not NativeExpr)
            {
                Elided++;
                var okLabel = new CilInstructionLabel();
                Expr.EmitAs(ctx, guarded, _f.Object);
                ctx.IL.Add(CilOpCodes.Brtrue, okLabel);
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                okLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                ClobberVolatiles();
                _regs[0] = guarded;
                Counter("arm64-call:direct:body-proven-null-check");
                return;
            }
            Counter("arm64-call:direct:null-check-decline:untyped");
        }
        // Body-proven bounds-checked reference element store. The
        // element type must be a reference type and the value already
        // assignable to it (the native store performs no covariance
        // check of its own; that leg is the separate store check), so
        // stelem.ref adds no check the native code did not perform.
        if (detectedKind == Arm64HelperKind.ArrayElementStore)
        {
            var array = GetRegRaw(0);
            var index = GetRegRaw(1);
            var value = GetRegRaw(2);
            if (array.Type is SzArrayTypeSignature { BaseType: { IsValueType: false } element }
                && array.Kind == ValueKind.Ref && array is not MarkerExpr and not NativeExpr
                && index.Kind is ValueKind.I4 or ValueKind.I8
                && value.Kind == ValueKind.Ref && value.Type is { IsValueType: false }
                && value is not MarkerExpr and not NativeExpr
                && IsAssignableToElement(value.Type, element))
            {
                Elided++;
                Expr.EmitAs(ctx, array, array.Type);
                Expr.EmitAs(ctx, index, _f.Int32);
                Expr.EmitAs(ctx, value, element);
                ctx.IL.Add(CilOpCodes.Stelem_Ref);
                ClobberVolatiles();
                Counter("arm64-call:direct:body-proven-array-store");
                return;
            }
            Counter("arm64-call:direct:array-store-decline:untyped");
        }
        // Body-proven reference exchange: the place must be a proven
        // reference place and the value assignable to its type, so
        // the generic Interlocked.Exchange names exactly the native
        // load-acquire/store-release loop and its barrier.
        if (detectedKind == Arm64HelperKind.AtomicExchangeRef)
        {
            var place = GetRegRaw(0);
            var value = GetRegRaw(1);
            if (place is AddressExpr { Target: { Type: { IsValueType: false } placeType } }
                && value.Kind == ValueKind.Ref && value.Type is { IsValueType: false }
                && value is not MarkerExpr and not NativeExpr
                && IsAssignableToElement(value.Type, placeType))
            {
                Elided++;
                var threading = new TypeReference(_module, _f.CorLibScope,
                    "System.Threading", "Interlocked");
                var parameter = new GenericParameterSignature(GenericParameterType.Method, 0);
                var signature = MethodSignature.CreateStatic(parameter, 1,
                    [new ByReferenceTypeSignature(parameter), parameter]);
                var method = new MethodSpecification(
                    new MemberReference(threading, "Exchange", signature),
                    new GenericInstanceMethodSignature([placeType]));
                place.Emit(ctx);
                Expr.EmitAs(ctx, value, placeType);
                ctx.IL.Add(CilOpCodes.Call, method);
                var oldLocal = NewLocal(placeType);
                ctx.IL.Add(CilOpCodes.Stloc, oldLocal);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(oldLocal);
                Counter("arm64-call:direct:body-proven-atomic-exchange");
                return;
            }
            Counter("arm64-call:direct:atomic-exchange-decline:untyped");
        }
        if (detectedKind is Arm64HelperKind.WriteBarrier or Arm64HelperKind.ClassInit or Arm64HelperKind.ArrayCheck)
        {
            Elided++;
            var a0k = GetRegRaw(0);
            Counter($"arm64-helper-elide:detected-{detectedKind}:x0={ExprForm(a0k)}");
            if (detectedKind != Arm64HelperKind.ClassInit
                || a0k is not MarkerExpr and not StringExpr && a0k.Kind != ValueKind.Ref)
                CounterElideDrop($"detected-{detectedKind}");
            ClobberVolatiles();
            if (detectedKind == Arm64HelperKind.ClassInit
                && (a0k is MarkerExpr or StringExpr || a0k.Kind == ValueKind.Ref))
                _regs[0] = a0k;
            return;
        }
        // The generic-context initialisation helpers the guard
        // proof recognises (the codegen wrapper by exact body
        // shape, the runtime initialiser by name or fast-path
        // shape) are the same boilerplate when called directly or
        // from a guard's cold block: the descriptor argument is
        // the return value and no managed state changes. Any
        // other target keeps the residue paths below.
        if (detectedKind == Arm64HelperKind.Unknown
            && ClassifyGuardHelper(targetVa) == Arm64HelperKind.ClassInit)
        {
            Elided++;
            var descriptor = GetRegRaw(0);
            ClobberVolatiles();
            _regs[0] = descriptor;
            Counter("arm64-call:direct:classinit-helper");
            return;
        }
        if (detectedKind == Arm64HelperKind.MathfRoundToInt)
        {
            var mIdx = FindStaticMethodIndex(_sym.Model, "UnityEngine.Mathf", "RoundToInt", 1);
            if (mIdx >= 0 && EmitManagedCall(ctx, mIdx, -1, null))
            {
                Elided++;
                return;
            }
            Elided++;
            var rounded = new ConvExpr(
                new MathCallExpr("Round", _f.Double, new ConvExpr(GetRegRaw(32), _f.Double)),
                _f.Int32);
            var loc = NewLocal(_f.Int32);
            rounded.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(loc);
            return;
        }
        if (detectedKind == Arm64HelperKind.Vector3Distance)
        {
            var mIdx = FindStaticMethodIndex(_sym.Model, "UnityEngine.Vector3", "Distance", 2);
            if (mIdx >= 0 && EmitManagedCall(ctx, mIdx, -1, null))
            {
                Elided++;
                return;
            }
            Elided++;
            var dx = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(32), GetRegRaw(35), ValueKind.R4);
            var dy = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(33), GetRegRaw(36), ValueKind.R4);
            var dz = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(34), GetRegRaw(37), ValueKind.R4);
            var d2 = new BinaryExpr(CilOpCodes.Add,
                new BinaryExpr(CilOpCodes.Add,
                    new BinaryExpr(CilOpCodes.Mul, dx, dx, ValueKind.R4),
                    new BinaryExpr(CilOpCodes.Mul, dy, dy, ValueKind.R4),
                    ValueKind.R4),
                new BinaryExpr(CilOpCodes.Mul, dz, dz, ValueKind.R4),
                ValueKind.R4);
            var dist = new ConvExpr(new MathCallExpr("Sqrt", _f.Double, new ConvExpr(d2, _f.Double)), _f.Single);
            var loc = NewLocal(_f.Single);
            dist.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
            ClobberVolatiles();
            _regs[32] = new LocalExpr(loc);
            return;
        }
        if (GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.ElementClass })
        {
            Elided++;
            var v0 = GetRegRaw(0);
            ClobberVolatiles();
            _regs[0] = v0;
            return;
        }
        var symName = _helpers?.ExportNames.GetValueOrDefault(targetVa) ?? _symbolNames?.GetValueOrDefault(targetVa);
        if (symName is not null)
        {
            // Decline modf when the out-pointer cannot be resolved to a store target, so the
            // call stays visible residue instead of silently dropping the integral part.
            if (symName is "modf" or "modff" && GetRegRaw(0) is StackAddrPlaceholder or AddressExpr)
            {
                var isSingle = symName == "modff";
                var floatSig = isSingle ? _f.Single : _f.Double;
                var intPartPtr = GetRegRaw(0);
                // Materialize the value before storing the integral part: the out-pointer may
                // alias the memory the value was read from.
                var valLocal = NewLocal(floatSig);
                Expr.EmitAs(ctx, GetRegRaw(32), floatSig);
                ctx.IL.Add(CilOpCodes.Stloc, valLocal);
                var valExpr = new LocalExpr(valLocal);
                Expr valD = isSingle ? new ConvExpr(valExpr, _f.Double) : valExpr;
                Expr truncD = new MathCallExpr("Truncate", _f.Double, valD);
                Expr truncTyped = isSingle ? new ConvExpr(truncD, _f.Single) : truncD;
                var intLocal = NewLocal(floatSig);
                Expr.EmitAs(ctx, truncTyped, floatSig);
                ctx.IL.Add(CilOpCodes.Stloc, intLocal);
                var intLocalExpr = new LocalExpr(intLocal);
                bool stored;
                if (intPartPtr is StackAddrPlaceholder modfSp)
                {
                    StoreStackSlot(ctx, modfSp.Key, isSingle ? 4 : 8, intLocalExpr);
                    stored = true;
                }
                else
                {
                    stored = _mem.Store(ctx, (AddressExpr)intPartPtr, null, 1, 0, isSingle ? 4 : 8, intLocalExpr);
                }
                if (stored)
                {
                    Elided++;
                    var frac = new BinaryExpr(CilOpCodes.Sub, valExpr, intLocalExpr, isSingle ? ValueKind.R4 : ValueKind.R8);
                    var fracLocal = NewLocal(floatSig);
                    Expr.EmitAs(ctx, frac, floatSig);
                    ctx.IL.Add(CilOpCodes.Stloc, fracLocal);
                    ClobberVolatiles();
                    _regs[32] = new LocalExpr(fracLocal);
                    return;
                }
            }
            // sincos(x, sin*, cos*) / sincosf: the angle is in the
            // first float register and both results are written
            // through the first two integer registers. Only stack
            // slots are proven store targets here; any other
            // pointer shape declines so the call stays residue
            // instead of dropping a result. The two slots must be
            // distinct, since the write order is not part of the
            // contract.
            if (symName is "sincos" or "sincosf"
                && GetRegRaw(0) is StackAddrPlaceholder sinSlot
                && GetRegRaw(1) is StackAddrPlaceholder cosSlot
                && sinSlot.Key != cosSlot.Key)
            {
                var isSingle = symName == "sincosf";
                var floatSig = isSingle ? _f.Single : _f.Double;
                var angleLocal = NewLocal(floatSig);
                Expr.EmitAs(ctx, GetRegRaw(32), floatSig);
                ctx.IL.Add(CilOpCodes.Stloc, angleLocal);
                Expr angle = new LocalExpr(angleLocal);
                if (isSingle) angle = new ConvExpr(angle, _f.Double);
                foreach (var (mathName, slot) in new[] { ("Sin", sinSlot), ("Cos", cosSlot) })
                {
                    Expr result = new MathCallExpr(mathName, _f.Double, angle);
                    if (isSingle) result = new ConvExpr(result, _f.Single);
                    var resultLocal = NewLocal(floatSig);
                    Expr.EmitAs(ctx, result, floatSig);
                    ctx.IL.Add(CilOpCodes.Stloc, resultLocal);
                    StoreStackSlot(ctx, slot.Key, isSingle ? 4 : 8, new LocalExpr(resultLocal));
                }
                Elided++;
                ClobberVolatiles();
                Counter($"arm64-call:sincos:{(isSingle ? "single" : "double")}");
                return;
            }
            if (BuildArm64Math(symName) is { } symMath)
            {
                Elided++;
                var res = NewLocal(symMath.Type!);
                symMath.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, res);
                ClobberVolatiles();
                _regs[32] = new LocalExpr(res);
                return;
            }
        }
        if (GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u } uExpr
            && _stubs.ToSig(_module, u.Index) is { } sig)
        {
            if (sig is SzArrayTypeSignature or ArrayTypeSignature)
                Counter($"arm64-marker-array:sig={TypeFormForCounter(sig)}:x1={(_regs.TryGetValue(1, out var ax1) ? ExprForm(ax1) : "absent")}"
                    + $":outcome={(sig is SzArrayTypeSignature && _regs.TryGetValue(1, out var alen) && !alen.IsMarker ? "newarr" : "decline")}");
            if (sig is SzArrayTypeSignature arrSig && _regs.TryGetValue(1, out var lenExpr) && !lenExpr.IsMarker)
            {
                Elided++;
                Expr.EmitAs(ctx, lenExpr, _f.Int32);
                ctx.IL.Add(CilOpCodes.Newarr, arrSig.BaseType.ToTypeDefOrRef());
                var arrLocal = NewLocal(arrSig);
                ctx.IL.Add(CilOpCodes.Stloc, arrLocal);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(arrLocal);
                return;
            }
            if (sig.IsValueType && _regs.TryGetValue(1, out var boxArg) && boxArg is AddressExpr or StackAddrPlaceholder)
            {
                Elided++;
                var valExpr = boxArg is AddressExpr ae
                    ? ae.Target
                    : LoadStackSlot(((StackAddrPlaceholder)boxArg).Key, Math.Max(1, _mem.ValueSize(sig)), MethodShape.IsFloat(sig));
                Expr.EmitAs(ctx, valExpr, sig);
                ctx.IL.Add(CilOpCodes.Box, sig.ToTypeDefOrRef());
                var boxLocal = NewLocal(_f.Object);
                ctx.IL.Add(CilOpCodes.Stloc, boxLocal);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(boxLocal);
                return;
            }
            if (!sig.IsValueType && sig is not SzArrayTypeSignature and not ArrayTypeSignature)
            {
                Elided++;
                ClobberVolatiles();
                var td = uExpr.Index >= 0 ? _stubs.GetTypeDef(uExpr.Index) : (_mem.TypeDefOf(sig) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
                _regs[0] = new NewObjExpr(sig, td, new RegisterTracker(_body, _f));
                return;
            }
            if (sig.IsValueType && !_regs.ContainsKey(1))
            {
                Elided++;
                CounterElideDrop($"value-marker-{_mem.SpecialTypeCategory(sig)}");
                ClobberVolatiles();
                return;
            }
        }
        if (GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } cu }
            && _stubs.ToSig(_module, cu.Index) is { IsValueType: false } castSig)
        {
            Elided++;
            Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
            ctx.IL.Add(CilOpCodes.Isinst, castSig.ToTypeDefOrRef());
            var castLocal = NewLocal(castSig);
            ctx.IL.Add(CilOpCodes.Stloc, castLocal);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(castLocal);
            return;
        }
        if (GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.MethodInfo or MarkerKind.Il2CppType or MarkerKind.StaticFields } markerX0)
        {
            // The generic-context initialisation boilerplate this
            // elision recognises returns its descriptor argument,
            // exactly as the class-initialisation helper does:
            // the guard loads that follow read through the same
            // descriptor. Dropping it left those loads reading an
            // unknown register.
            Elided++;
            Counter($"arm64-elide-marker-preserve:{markerX0.Marker}");
            ClobberVolatiles();
            _regs[0] = markerX0;
            return;
        }

        // PLT veneer / exported-name identity for runtime helpers whose
        // managed meaning is proven by name plus argument shape. Copy
        // routines stay residue here (place-typed emission owns them).
        var pltName = _helpers?.ExportNames.GetValueOrDefault(targetVa)
            ?? _symbolNames?.GetValueOrDefault(targetVa);
        if (pltName is not null && TryEmitNamedHelper(ctx, pltName)) return;
        Counter($"arm64-call:direct:unresolved-args:head{HeadShape(_sym.Registration.Reader, targetVa)}:x0{GetRegRaw(0).GetType().Name}{(GetRegRaw(0) is MarkerExpr mx0 ? "/" + mx0.Marker : "")}:x1{GetRegRaw(1).GetType().Name}{(GetRegRaw(1) is MarkerExpr mx1 ? "/" + mx1.Marker : "")}:x2{GetRegRaw(2).GetType().Name}");
        Counter($"arm64-call:direct:unresolved-head:{HeadShape(_sym.Registration.Reader, targetVa)}:export{(_helpers?.ExportNames.ContainsKey(targetVa) == true || _symbolNames?.ContainsKey(targetVa) == true ? "yes" : "no")}");
        Counter($"arm64-call:direct:unresolved:symbol{(_sym.Map.SymbolAt(targetVa) is null ? "no" : "yes")}:export{(_helpers?.ExportNames.ContainsKey(targetVa) == true || _symbolNames?.ContainsKey(targetVa) == true ? "yes" : "no")}:helper{ClassifyNativeHelper(targetVa)}:x0{GetRegRaw(0).GetType().Name}:x1{GetRegRaw(1).GetType().Name}");
        // Runtime-API export names are fixed vocabulary; any other
        // name stays anonymous so the next identity slice is ranked
        // by proven name, not by shape alone.
        Counter($"arm64-call:direct:unresolved-name:{(pltName is not null && pltName.StartsWith("il2cpp_", StringComparison.Ordinal) ? pltName : pltName is null ? "none" : "other-export")}:kind={_helpers?.KindOf(targetVa) ?? Runtime.RuntimeHelperKind.Unknown}:x0{GetRegRaw(0).GetType().Name}");
        Counter($"arm64-call:direct:unresolved-head-name:{HeadShape(_sym.Registration.Reader, targetVa)}:name={(pltName is not null && pltName.StartsWith("il2cpp_", StringComparison.Ordinal) ? pltName : pltName is null ? "none" : "other-export")}:x0{GetRegRaw(0).GetType().Name}/{GetRegRaw(0).Kind}:x1{GetRegRaw(1).GetType().Name}/{GetRegRaw(1).Kind}");
        // A constant x0 at an unresolved sub target: classify what
        // the constant addresses (a metadata-usage cell, a cell
        // adjacent to the usage pool, other mapped data, or a small
        // integer) so a metadata-initialisation shape is ranked by
        // evidence, not guessed from the head alone. Generic buckets
        // only; the address itself never leaves this counter.
        if (GetRegRaw(0) is ConstExpr constX0)
        {
            var va = unchecked((ulong)constX0.Value);
            var cell = _sym.TryGetUsage(va, out var usage)
                ? $"usage-{usage.Kind}"
                : va < 0x10000 ? "small"
                : _sym.NearestUsageDistance(va) switch
                {
                    null => "no-usage-pool",
                    0 => "usage",
                    <= 8 => "usage-adjacent8",
                    <= 0x1000 => "usage-near",
                    _ => _sym.Registration.Reader.IsMapped(va) ? "mapped" : "unmapped",
                };
            Counter($"arm64-call:direct:unresolved-const-x0:{cell}"
                + $":head{HeadShape(_sym.Registration.Reader, targetVa)}"
                + $":x1{GetRegRaw(1).GetType().Name}:result{(ReturnRegisterUsed() switch { true => "used", false => "discarded", null => "unknown" })}");
            if (cell == "small")
            {
                // A small-integer first argument at an unnamed
                // target: the constant class, the other argument
                // forms and the target body's own shape (mnemonic
                // sequence, first inner call name class, descriptor
                // offsets read through x0/x1) rank whether this is
                // one helper with a proven role or many unrelated
                // calls. The target bucket is a hash class only;
                // no address or name leaves the counter.
                var bodyShape = UnresolvedBodyShape(targetVa);
                Counter($"arm64-call:direct:unresolved-small-x0"
                    + $":value{(constX0.Value == 0 ? "0" : constX0.Value == 1 ? "1"
                        : constX0.Value is >= 2 and <= 15 ? "2-15"
                        : constX0.Value is >= 16 and <= 255 ? "16-255"
                        : constX0.Value < 0 ? "negative" : "256+")}"
                    + $":x1={ExprForm(GetRegRaw(1))}:x2={ExprForm(GetRegRaw(2))}"
                    + $":x3={ExprForm(GetRegRaw(3))}:v0={ExprForm(GetRegRaw(32))}"
                    + $":targetbucket{(targetVa >> 4) % 16}"
                    + $":body={bodyShape}");
            }
        }
        Unresolved++;
        var name = _helpers?.ExportNames.GetValueOrDefault(targetVa)
            ?? _symbolNames?.GetValueOrDefault(targetVa)
            ?? $"sub_{targetVa - _sym.Registration.Reader.ImageBase:X}";
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        EmitFourCallNativeArgs(ctx);
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        var tmp = NewLocal(_f.Int64);
        _callNativeResultLocals.Add(tmp);
        _callNativeResultKind[tmp] =
            pltName is not null && pltName.StartsWith("il2cpp_", StringComparison.Ordinal)
                ? pltName
                : pltName is not null ? "other-export"
                : $"sub:{ClassifyNativeHelper(targetVa)}"
                  + $":x0={ExprForm(GetRegRaw(0))}:x1={ExprForm(GetRegRaw(1))}";
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
        ClobberVolatiles();
        _regs[0] = new LocalExpr(tmp);
        // A scalar float read of v0 before any redefinition, call
        // or branch, with x0 unread, proves this unresolved call
        // returned a float in v0: the CallNative placeholder is
        // the call's one residue and its result bits carry the
        // float, exactly as the x0 placeholder carries an integer
        // or reference result. A packed read, an x0 read first, or
        // a consumer behind a join declines, leaving the unknown
        // register residue visible.
        ModelFloatReturn(tmp, "unresolved");
        _ = pc;
    }

    private void ModelFloatReturn(CilLocalVariable resultLocal, string site)
    {
        var floatReturn = FloatReturnConsumer(out var floatForm);
        Counter($"arm64-call:{site}-float-return:{floatForm}");
        if (floatReturn is { } floatKind)
            _regs[32] = new BitCastExpr(new LocalExpr(resultLocal),
                floatKind == ValueKind.R8 ? _f.Double : _f.Single);
    }

    internal static bool FloatReturnProven(
        bool v0ScalarRead, bool x0ReadFirst, bool packedRead) =>
        v0ScalarRead && !x0ReadFirst && !packedRead;

    // A scalar float read of v0 before any redefinition proves the
    // unresolved call returned a float in v0, provided x0 was not
    // read first (both registers read is a struct return shape, not
    // a scalar float) and the read is not packed. The consumer may
    // sit behind branches: following an edge into a block whose
    // only predecessor is the block being scanned keeps the value
    // identity exact, while a join block could carry v0 from
    // another predecessor, so joins, loops and indirect branches
    // decline. A following managed call whose every candidate
    // takes a float parameter in v0 and does not consume x0 is the
    // same proof through the call argument.
    private ValueKind? FloatReturnConsumer(out string form)
    {
        form = "none";
        if (_curInsns is null || _currentBlock is null) return null;
        var visited = new HashSet<Arm64Block> { _currentBlock };
        var result = ScanFloatConsumer(_currentBlock, _curInsnIdx + 1,
            x0Read: false, depth: 0, visited, out form);
        return result;
    }

    private ValueKind? ScanFloatConsumer(Arm64Block block, int start,
        bool x0Read, int depth, HashSet<Arm64Block> visited, out string form)
    {
        form = "end";
        var defs = new List<int>();
        var reads = new List<int>();
        var budget = 40;
        for (var i = start; i < block.End && budget-- > 0; i++)
        {
            var item = _curInsns![i];
            var ins = item.Ins;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if (!x0Read)
                {
                    var argKind = ins.Mnemonic == Arm64Mnemonic.BL
                        ? ManagedFloatArgKind(Arm64Lifter.BranchTarget(item.Address, ins, 0))
                        : IndirectFloatArgKind(ins);
                    if (argKind is { } provenKind)
                    {
                        form = depth == 0 ? $"callarg-{provenKind}" : $"succ-callarg-{provenKind}";
                        return provenKind;
                    }
                }
                form = x0Read ? "x0-then-call"
                    : ins.Mnemonic == Arm64Mnemonic.BL
                        && _sym.Map.CandidatesAt(
                            Arm64Lifter.BranchTarget(item.Address, ins, 0)).Count > 0
                        ? "call-managed" : "call";
                return null;
            }
            if (ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BR
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
            {
                defs.Clear(); reads.Clear();
                Arm64Lifter.ClassifyOperands(ins, defs, reads);
                if (reads.Contains(32))
                {
                    form = "branch-v0";
                    return null;
                }
                var branchX0 = x0Read || reads.Contains(0);
                if (!branchX0 && ins.Mnemonic == Arm64Mnemonic.B
                    && ManagedFloatArgKind(Arm64Lifter.BranchTarget(item.Address, ins, 0)) is { } tailKind)
                {
                    form = $"tailarg-{tailKind}";
                    return tailKind;
                }
                return FollowFloatSuccessors(block, branchX0, depth, visited,
                    out form, branch: true);
            }
            if (ins.Mnemonic == Arm64Mnemonic.RET)
            {
                var retKind = Expr.KindOf(_shape.ReturnType);
                if (retKind is ValueKind.R4 or ValueKind.R8 && !x0Read)
                {
                    form = depth == 0 ? $"ret-{retKind}" : $"succ-ret-{retKind}";
                    return FloatReturnProven(true, false, false) ? retKind : null;
                }
                form = x0Read ? "x0-then-ret" : "ret-other";
                return null;
            }
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (reads.Contains(32))
            {
                var scalarKind = V0ScalarReadKind(ins);
                if (scalarKind is null)
                {
                    form = "packed";
                    return null;
                }
                if (reads.Contains(0) || x0Read)
                {
                    form = "both";
                    return null;
                }
                form = depth == 0 ? $"read-{scalarKind}" : $"succ-read-{scalarKind}";
                return FloatReturnProven(true, x0Read, false) ? scalarKind : null;
            }
            if (defs.Contains(32))
            {
                form = x0Read ? "x0-then-v0-redefined" : "v0-redefined";
                return null;
            }
            if (reads.Contains(0)) x0Read = true;
        }
        return FollowFloatSuccessors(block, x0Read, depth, visited,
            out form, branch: false);
    }

    private ValueKind? FollowFloatSuccessors(Arm64Block block, bool x0Read,
        int depth, HashSet<Arm64Block> visited, out string form, bool branch)
    {
        form = x0Read ? (branch ? "x0-then-branch" : "x0-then-end")
            : branch ? "branch" : "end";
        if (x0Read || depth >= 3) return null;
        ValueKind? proven = null;
        var provenForm = form;
        foreach (var succ in block.Successors.Distinct())
        {
            // A join successor may carry v0 from another
            // predecessor; it proves the read value is this
            // call's result only when every predecessor is a
            // block already scanned untouched on a path from the
            // call (the diamond shape: both arms converge with
            // v0 unread and unredefined). A predecessor outside
            // the scanned set declines.
            if (succ.IsTrap || visited.Contains(succ)
                || !succ.Predecessors.All(visited.Contains))
            {
                if (succ.Predecessors.Count > 1) form = "branch-join";
                continue;
            }
            visited.Add(succ);
            var kind = ScanFloatConsumer(succ, succ.Start, x0Read: false,
                depth + 1, visited, out var succForm);
            if (kind is null)
            {
                // A packed read or an x0-first read on another
                // outgoing path contradicts the scalar-float
                // reading; decline rather than seed one path.
                if (succForm is "packed" or "both" or "branch-v0"
                    || succForm.StartsWith("x0-then", StringComparison.Ordinal))
                {
                    form = $"succ-decline-{succForm}";
                    return null;
                }
                continue;
            }
            if (proven is { } prior && prior != kind)
            {
                form = "succ-width-disagree";
                return null;
            }
            proven = kind;
            provenForm = succForm;
        }
        if (proven is not null) form = provenForm;
        return proven;
    }

    // The float kind a managed call target takes in v0, when every
    // candidate at the target agrees on a float parameter in v0
    // and none consumes x0 (a receiver or integer parameter there
    // would make the shape a both-registers return). Ambiguous or
    // non-managed targets decline.
    private ValueKind? IndirectFloatArgKind(in Arm64Instruction ins)
    {
        // An indirect call through a register carrying a
        // method-info marker names its target exactly; the same
        // float-parameter proof applies. Any other target form
        // declines.
        if (ins.OperandCount < 1
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register)
            return null;
        var key = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
        if (!_regs.TryGetValue(key, out var target)
            || target is not MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } usage })
            return null;
        return usage.Kind switch
        {
            MetadataUsageKind.MethodRef
                when (uint)usage.Index < (uint)_sym.Registration.MethodSpecs.Count =>
                ShapeFloatArgKind(
                    _sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex,
                    usage.Index),
            MetadataUsageKind.MethodDef => ShapeFloatArgKind(usage.Index, -1),
            _ => null,
        };
    }

    private ValueKind? ManagedFloatArgKind(ulong targetVa)
    {
        var candidates = _sym.Map.CandidatesAt(targetVa);
        if (candidates.Count == 0 || candidates.Count > 8) return null;
        ValueKind? kind = null;
        foreach (var candidate in candidates)
        {
            var candidateKind = ShapeFloatArgKind(
                candidate.MethodIndex, candidate.MethodSpecIndex);
            if (candidateKind is null) return null;
            if (kind is { } prior && prior != candidateKind) return null;
            kind = candidateKind;
        }
        return kind;
    }

    private ValueKind? ShapeFloatArgKind(int methodIndex, int specIndex)
    {
        if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length)
            return null;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration,
            _stubs, _mem, _module, methodIndex,
            specIndex, forCallSite: true);
        var layout = Arm64NamedCall.Layout(!shape.IsStatic,
            shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        ValueKind? candidateKind = null;
        for (var i = 0; i < shape.Parameters.Count; i++)
        {
            var alloc = layout[(shape.IsStatic ? 0 : 1) + i];
            if (alloc.Place == Arm64NamedCall.ArgPlace.VReg && alloc.Index == 0
                && Expr.KindOf(shape.Parameters[i]) is ValueKind.R4 or ValueKind.R8)
                candidateKind = Expr.KindOf(shape.Parameters[i]);
        }
        var consumesX0 = layout.Take(layout.Length - 1).Any(a =>
            a.Place == Arm64NamedCall.ArgPlace.XReg && a.Index == 0);
        return candidateKind is null || consumesX0 ? null : candidateKind;
    }

    // The scalar width a v0 read proves, or null for a packed or
    // vector read whose lanes a scalar float cannot name.
    private static ValueKind? V0ScalarReadKind(in Arm64Instruction ins)
    {
        ValueKind? kind = null;
        for (var oi = 0; oi < ins.OperandCount; oi++)
        {
            if (ins.GetOperand(oi).Kind != Arm64OperandKind.Register) continue;
            var rop = (Arm64RegisterOperand)ins.GetOperand(oi);
            if (Arm64Lifter.RegKey(rop) != 32) continue;
            if (rop.Value.Kind < Arm64RegisterKind.VScalar) continue;
            var readKind = rop.Value.VKind switch
            {
                Arm64RegisterVKind.S when rop.Value.ElementCount <= 1 => ValueKind.R4,
                Arm64RegisterVKind.D when rop.Value.ElementCount <= 1 => ValueKind.R8,
                _ => (ValueKind?)null,
            };
            if (readKind is null) return null;
            if (kind is not null && kind != readKind) return null;
            kind = readKind;
        }
        return kind;
    }



    private bool IsAssignableToElement(TypeSignature value, TypeSignature element)
    {
        if (SignatureComparer.Default.Equals(value, element)) return true;
        if (element.FullName == "System.Object") return !value.IsValueType;
        var valueDef = _mem.TypeDefOf(value);
        var elementDef = _mem.TypeDefOf(element);
        return valueDef >= 0 && elementDef >= 0
            && _mem.IsDerivedFromOrImplements(valueDef, elementDef);
    }

    private IEnumerable<(MarkerExpr Marker, Arm64NamedCall.ArgAlloc Alloc)> MethodInfoMarkers()
    {
        for (var r = 0; r < 8; r++)
            if (_regs.TryGetValue(r, out var e) && e is MarkerExpr { Marker: MarkerKind.MethodInfo } m)
                yield return (m, new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, r));
        foreach (var (key, e) in _slots)
            if (e is MarkerExpr { Marker: MarkerKind.MethodInfo } m && key + _spDelta >= 0)
                yield return (m, new Arm64NamedCall.ArgAlloc(
                    Arm64NamedCall.ArgPlace.Stack, (int)(key + _spDelta)));
    }

    private bool MarkerAtLayoutPosition(int methodIndex, int specIndex, Arm64NamedCall.ArgAlloc alloc)
    {
        if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            methodIndex, specIndex, forCallSite: true);
        var layout = Arm64NamedCall.Layout(!shape.IsStatic,
            shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        return layout[^1] == alloc;
    }

    private IReadOnlyList<IcfNativeArgument?> NativeIntRegisterEvidence()
    {
        var args = new IcfNativeArgument?[8];
        for (var r = 0; r < 8; r++)
        {
            if (!_regs.TryGetValue(r, out var expr)) continue;
            args[r] = expr switch
            {
                ConstExpr c => new IcfNativeArgument(Kind: c.Kind, IsConstant: true, ConstantValue: c.Value),
                MarkerExpr or NativeExpr or StackAddrPlaceholder => null,
                AddressExpr a => new IcfNativeArgument(a.Target.Type, a.Target.Kind,
                    _mem.TypeDefOf(a.Target.Type)),
                NewObjExpr n => new IcfNativeArgument(n.Type, ValueKind.Ref, _mem.TypeDefOf(n.Type)),
                _ when expr.Type is not null => new IcfNativeArgument(expr.Type, expr.Kind,
                    _mem.TypeDefOf(expr.Type)),
                _ => null,
            };
        }
        return args;
    }

    // Generic body shape of an unnamed call target, counters only:
    // the mnemonic sequence to the first return (capped), the name
    // class of the first inner call, and the descriptor offsets
    // read through the first two argument registers.
    private string UnresolvedBodyShape(ulong targetVa)
    {
        var reader = _sym.Registration.Reader;
        var bytes = reader.Slice(targetVa, 192);
        var mnemonics = new List<string>();
        var innerCall = "none";
        var offsets = new SortedSet<string>();
        for (var off = 0; off + 4 <= bytes.Length && mnemonics.Count < 24; off += 4)
        {
            var ins = Arm64Instruction.Decode(
                BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) break;
            if (ins.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
                or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
            // Operand forms for the arithmetic/compare core only:
            // register and small-immediate operands are generic
            // shape, and they decide whether a wrapper body is one
            // proven operation or many unrelated ones. Branch
            // targets and addresses never enter the counter.
            var mnemonic = ins.Mnemonic.ToString().ToLowerInvariant();
            if (ins.Mnemonic is Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE
                or Arm64Mnemonic.FCSEL or Arm64Mnemonic.FCVT or Arm64Mnemonic.FMUL
                or Arm64Mnemonic.FMOV or Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB
                or Arm64Mnemonic.CMP or Arm64Mnemonic.CSEL or Arm64Mnemonic.MOV
                or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOVI)
            {
                var ops = new List<string>();
                for (var oi = 0; oi < ins.OperandCount; oi++)
                {
                    var op = ins.GetOperand(oi);
                    ops.Add(op.Kind switch
                    {
                        Arm64OperandKind.Register =>
                            ((Arm64RegisterOperand)op).Value.ToString().ToLowerInvariant(),
                        Arm64OperandKind.Immediate =>
                            ((Arm64ImmediateOperand)op) is var imm
                                ? imm.IsFloat
                                    ? "#" + imm.ValueAsFloat.ToString("R",
                                        System.Globalization.CultureInfo.InvariantCulture)
                                    : imm.Value is >= -4096 and <= 4096
                                        ? "#" + imm.Value : "#big"
                                : "#?",
                        Arm64OperandKind.Memory =>
                            ((Arm64MemoryOperand)op).Accessor is var acc
                                ? $"[{acc.BaseRegister.ToString().ToLowerInvariant()}"
                                  + (acc.Immediate != 0 ? $"+{acc.Immediate}" : "") + "]"
                                : "[?]",
                        Arm64OperandKind.Enum =>
                            ((Arm64EnumOperand)op).AsConditional.ToString().ToLowerInvariant(),
                        _ => op.Kind.ToString().ToLowerInvariant(),
                    });
                }
                mnemonic += "(" + string.Join(",", ops) + ")";
            }
            mnemonics.Add(mnemonic);
            if (ins.Mnemonic == Arm64Mnemonic.BL && innerCall == "none")
            {
                var innerVa = Arm64Lifter.BranchTarget(targetVa + (ulong)off, ins, 0);
                var innerName = _helpers?.ExportNames.GetValueOrDefault(innerVa)
                    ?? _symbolNames?.GetValueOrDefault(innerVa);
                // Fixed CRT vocabulary names itself; any other export
                // stays anonymous (length class only) so an identity
                // slice is ranked by proven name, not by shape.
                innerCall = innerName is null ? "sub"
                    : innerName.StartsWith("il2cpp_", StringComparison.Ordinal) ? innerName
                    : innerName is "modf" or "modff" or "sincos" or "sincosf"
                        or "round" or "roundf" or "trunc" or "truncf"
                        or "floor" or "floorf" or "ceil" or "ceilf"
                        or "rint" or "rintf" or "nearbyint" or "nearbyintf"
                        or "fmod" or "fmodf" or "remainder" or "remainderf"
                        or "ldexp" or "ldexpf" or "frexp" or "frexpf"
                        ? "export:" + innerName
                    : $"export:len{Math.Min(innerName.Length, 40)}";
            }
            if (ins.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB
                    or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSW
                && ins.OperandCount >= 2
                && ins.GetOperand(1).Kind == Arm64OperandKind.Memory)
            {
                var acc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
                var baseKey = Arm64Lifter.RawRegKey(acc.BaseRegister);
                if (baseKey is 0 or 1 && acc.Immediate is >= 0 and <= 0x400)
                    offsets.Add($"x{baseKey}+{acc.Immediate:X}");
            }
            if (ins.Mnemonic == Arm64Mnemonic.RET) break;
        }
        return string.Join("+", mnemonics)
            + $":inner={innerCall}"
            + $":loads={(offsets.Count == 0 ? "none" : string.Join(",", offsets.Take(6)))}";
    }

    private bool? ReturnRegisterUsed()
    {
        if (_curInsns is null) return null;
        var defs = new List<int>();
        var reads = new List<int>();
        for (var k = _curInsnIdx + 1; k < Math.Min(_curInsns.Count, _curInsnIdx + 9); k++)
        {
            var ins = _curInsns[k].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET) return null;
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (reads.Contains(0) || reads.Contains(32)) return true;
            if (defs.Contains(0) && defs.Contains(32)) return false;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) return null;
        }
        return null;
    }

    private bool TryEmitAdjustorCall(EmitContext ctx, ulong implVa)
    {
        var x0 = GetRegRaw(0);
        if (x0.Kind != ValueKind.Ref || x0.Type is null || x0 is MarkerExpr or NativeExpr or ConstExpr)
            return false;
        var candidates = _sym.Map.CandidatesAt(implVa);
        if (candidates.Count == 0) return false;
        var recvTd = _mem.TypeDefOf(x0.Type);
        var s = IcfResolver.Choose(candidates, recvTd, _sym.Metadata, _sym.Registration, _sym.Names,
            ctx.InfoLog, receiverType: x0.Type, stubs: _stubs, module: _module,
            context: new IcfCallContext(
                CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length
                    ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                CallerMethodIndex: _shape.MethodIndex,
                CrossCallerProfile: _icfProfile ?? _helpers?.IcfProfile,
                NativeArguments: NativeIntRegisterEvidence(),
                NativeArgumentsAreIntRegisters: true));
        if (s is null) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            s.MethodIndex, s.MethodSpecIndex, forCallSite: true);
        if (shape.IsStatic || !shape.DeclaringIsValueType) return false;
        var declTd = (uint)s.MethodIndex < (uint)_sym.Metadata.Methods.Length
            ? _sym.Metadata.Methods[s.MethodIndex].DeclaringType : -1;
        var declSig = declTd >= 0 ? _stubs.TypeRefFor(_module, declTd)?.ToTypeSignature(true) : null;
        if (declSig is null) return false;
        // Receiver must be the boxed value type, a base of it, or an
        // interface it implements; anything else declines.
        if (recvTd >= 0 && declTd >= 0 && recvTd != declTd
            && !_mem.IsStrictDerivedFrom(declTd, recvTd)
            && !_sym.Metadata.TypeDefinitions[recvTd].IsInterface
            && x0.Type.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"))
            return false;
        Counter("arm64-call:direct:adjustor");
        var unboxed = new UnboxAddressExpr(x0, declSig);
        if (!EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex, unboxed)) return false;
        ctx.RecordAliasNote(s);
        return true;
    }

    // Bounded byte copy/zero of a proven struct place. The copy is an
    // assignment only when the source place proves a struct type of
    // exactly the copied size and the destination is a stack slot or
    // address of that same type (or an unbound stack slot, which the
    // copy itself binds). Any other shape stays named residue:
    // copying bytes into an unproven destination would hide the field
    // semantics the census keeps visible.
    internal static bool IsStructCopyName(string name) =>
        name is "memcpy" or "memmove" or "memset";

    internal static bool IsExactStructCopySize(long copySize, int structSize) =>
        copySize > 0 && copySize == structSize;

    private bool TryEmitCopyHelper(EmitContext ctx, string name)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoArm64StructCopy)) return false;
        var dst = GetRegRaw(0);
        var sizeExpr = GetRegRaw(2);
        if (sizeExpr is not ConstExpr { Value: > 0 and <= 4096 } sizeConst)
        {
            if (TryEmitGenericDynamicCopy(ctx, name, dst, GetRegRaw(1), sizeExpr))
                return true;
            Counter($"arm64-copy-decline:{name}:size-{ExprForm(sizeExpr)}"
                + $":dst-{ExprForm(dst)}:src-{ExprForm(GetRegRaw(1))}");
            return false;
        }
        var size = (int)sizeConst.Value;

        // A proven struct place behind an address expression, or
        // behind array-element address arithmetic the place resolver
        // already proves (array data base plus a scaled index, in
        // either association). The arithmetic form alone proves
        // nothing: the resolver requires the array type and an exact
        // element stride, and the copy size must still equal the
        // element type's size below.
        AddressExpr? ResolvePlaceAddress(Expr expr)
        {
            if (expr is AddressExpr address
                && address.Target is LocalExpr or ArgExpr or FieldExpr
                    or StaticFieldExpr or ArrayElementExpr or ThisStructExpr
                    or IndirectStructExpr)
                return address;
            if (TryResolveEmbeddedArrayElementAddress(expr, _mem.ArrayDataOffset)
                    is AddressExpr embedded)
                return embedded;
            if (expr is BinaryExpr { Op.Code: CilCode.Add, Left: var inner, Right: ConstExpr { Value: var disp } }
                && disp == _mem.ArrayDataOffset
                && TryResolveArrayElementAddress(inner, disp) is AddressExpr element)
                return element;
            if (expr is BinaryExpr { Op.Code: CilCode.Add, Left: ConstExpr { Value: var disp2 }, Right: var inner2 }
                && disp2 == _mem.ArrayDataOffset
                && TryResolveArrayElementAddress(inner2, disp2) is AddressExpr element2)
                return element2;
            // A spill/join local whose native register only ever holds
            // one field address of one base instance is that field
            // place; the address arithmetic alone proves nothing, the
            // reaching definitions do.
            if (expr is LocalExpr addressLocal)
            {
                if (TryNativeAddressLocal(addressLocal, out var addressBase, out var addressOffset, out var addrReason)
                    && addressBase is not null
                    && _mem.ResolveFieldAddress(addressBase, addressOffset) is { } fieldPlace)
                {
                    Counter("arm64-copy:address-local");
                    return fieldPlace;
                }
                Counter($"arm64-copy-decline:address-local:{addrReason}");
            }
            // A static-fields marker (plus a constant displacement) is
            // the static field place at that displacement.
            if (TryFlattenMarkerAdd(expr, out var marker, out var markerDisp)
                && marker.Marker == MarkerKind.StaticFields
                && _mem.ResolveFieldAddress(marker, markerDisp) is { } staticPlace)
            {
                Counter("arm64-copy:static-marker");
                return staticPlace;
            }
            // Instance-plus-constant field address arithmetic.
            if (expr is BinaryExpr { Op.Code: CilCode.Add or CilCode.Sub } fieldAdd
                && TryFieldAddressArithmetic(fieldAdd) is { } arithPlace)
                return arithPlace;
            // Array data through a byte-offset induction local whose
            // congruence to the element size is proven natively.
            if (TryArrayByteOffsetPlace(expr) is { } bytePlace)
                return bytePlace;
            // A dynamic stack buffer already bound to a generic local
            // by a proven klass-size copy is that local's address.
            if (TryDynamicBufferLocal(expr, out var bufferLocal, out _))
                return new AddressExpr(new LocalExpr(bufferLocal));
            return null;
        }

        (TypeSignature Type, Expr Value)? ResolveSource(Expr expr, int copySize)
        {
            if (expr is StackAddrPlaceholder sp
                && TryFindStackStruct(sp.Key, out var start, out var entry)
                && start == sp.Key && Expr.KindOf(entry.Type) == ValueKind.Struct)
            {
                if (IsExactStructCopySize(copySize, _mem.ValueSize(entry.Type)))
                    return (entry.Type, new LocalExpr(entry.Local));
                // A copy of exactly the first field's size out of a
                // larger bound struct is that field's value.
                if (_mem.ValueSize(entry.Type) > copySize
                    && FirstFieldPlace(new LocalExpr(entry.Local), entry.Type, copySize) is { } firstField)
                {
                    Counter("arm64-copy:parent-field-src");
                    return firstField;
                }
                return (entry.Type, new LocalExpr(entry.Local));
            }
            if (ResolvePlaceAddress(expr) is { Target: { Type: { } targetType } target }
                && Expr.KindOf(targetType) == ValueKind.Struct)
                return (targetType, target);
            // A by-reference local/argument of a struct type is that
            // struct place: the register holds its address.
            if (expr is LocalExpr or ArgExpr
                && expr.Type is ByReferenceTypeSignature { BaseType: { } byRefType }
                && Expr.KindOf(byRefType) == ValueKind.Struct)
            {
                Counter("arm64-copy:byref-struct-src");
                return (byRefType, new IndirectStructExpr(byRefType, expr));
            }
            return null;
        }

        var dstAddress = ResolvePlaceAddress(dst);

        if (name == "memset")
        {
            if (GetRegRaw(1) is ConstExpr { Value: 0 }
                && dst is StackAddrPlaceholder memsetDst
                && TryFindStackStruct(memsetDst.Key, out var memsetStart, out var memsetEntry)
                && memsetStart == memsetDst.Key
                && Expr.KindOf(memsetEntry.Type) == ValueKind.Struct
                && IsExactStructCopySize(size, _mem.ValueSize(memsetEntry.Type)))
            {
                Elided++;
                ctx.IL.Add(CilOpCodes.Ldloca, memsetEntry.Local);
                ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(memsetEntry.Type));
                ClobberVolatiles();
                _regs[0] = dst;
                Counter("arm64-copy:memset-struct");
                return true;
            }
            // Zeroing a proven struct field/element/local place of
            // exactly the copied size is initobj on that place; the
            // address expression itself proves the place identity.
            if (GetRegRaw(1) is ConstExpr { Value: 0 }
                && dstAddress is { Target: { Type: { } memsetType } }
                && Expr.KindOf(memsetType) == ValueKind.Struct
                && IsExactStructCopySize(size, _mem.ValueSize(memsetType)))
            {
                Elided++;
                dstAddress.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(memsetType));
                ClobberVolatiles();
                _regs[0] = dst;
                Counter("arm64-copy:memset-address");
                return true;
            }
            // Zeroing a run of fields that tiles the copied range
            // exactly is a default assignment to each field in the
            // run; padding between fields is unobservable.
            if (GetRegRaw(1) is ConstExpr { Value: 0 }
                && dstAddress is { Target: FieldExpr }
                && TryEmitFieldRunMemset(ctx, dstAddress, size))
            {
                Elided++;
                ClobberVolatiles();
                _regs[0] = dst;
                Counter("arm64-copy:memset-field-run");
                return true;
            }
            Counter($"arm64-copy-decline:memset:place:dst-{ExprForm(dst)}:size{size}"
                + $":{CopyPlaceDetail(dst, size)}");
            return false;
        }

        // A copy between generic-parameter places (or a stack buffer
        // and one) of more than a pointer is the assignment of that
        // parameter value, whatever the donor instantiation's size.
        if (TryEmitGenericParamCopy(ctx, name, dst, GetRegRaw(1), size))
            return true;

        var source = ResolveSource(GetRegRaw(1), size);
        if (source is null && GetRegRaw(1) is StackAddrPlaceholder unboundSrc
            && !TryFindStackStruct(unboundSrc.Key, out _, out _))
        {
            // The destination place proves the type; the source stack
            // slot is bound to it and populated from its field slots.
            // The destination may be a bound stack slot or a proven
            // struct place behind an address expression.
            TypeSignature? boundType = null;
            if (dst is StackAddrPlaceholder boundDst
                && TryFindStackStruct(boundDst.Key, out var boundStart, out var boundEntry)
                && boundStart == boundDst.Key
                && Expr.KindOf(boundEntry.Type) == ValueKind.Struct)
                boundType = boundEntry.Type;
            else if (dst is StackAddrPlaceholder parentDst
                && TryFindStackStruct(parentDst.Key, out var parentStart, out var parentEntry)
                && parentStart == parentDst.Key
                && Expr.KindOf(parentEntry.Type) == ValueKind.Struct
                && _mem.ValueSize(parentEntry.Type) > size
                && FirstFieldPlace(new LocalExpr(parentEntry.Local), parentEntry.Type, size) is { } parentField)
                boundType = parentField.Type;
            else if (dstAddress is { Target: { Type: { } placeType } }
                && Expr.KindOf(placeType) == ValueKind.Struct)
                boundType = placeType;
            if (boundType is not null
                && IsExactStructCopySize(size, _mem.ValueSize(boundType)))
            {
                var srcLocal = BindStackStruct(ctx, unboundSrc.Key, boundType);
                source = (boundType, new LocalExpr(srcLocal));
                Counter($"arm64-copy:{name}-src-bound-by-dst");
            }
        }
        if (source is null
            && GetRegRaw(1) is StackAddrPlaceholder slotSrc
            && dst is StackAddrPlaceholder slotDst
            && !TryFindStackStruct(slotSrc.Key, out _, out _)
            && !TryFindStackStruct(slotDst.Key, out _, out _)
            && SlotContentStructType(slotSrc.Key, size) is { } slotType)
        {
            var slotLocal = BindStackStruct(ctx, slotSrc.Key, slotType);
            source = (slotType, new LocalExpr(slotLocal));
            Counter($"arm64-copy:{name}-src-bound-by-slots");
        }
        if (source is null || !IsExactStructCopySize(size, _mem.ValueSize(source.Value.Type)))
        {
            Counter($"arm64-copy-decline:{name}:src-{ExprForm(GetRegRaw(1))}"
                + $":dst-{ExprForm(dst)}:size{size}"
                + $":{(source is null ? "unproven" : "size")}"
                + $":srcplace-{CopyPlaceDetail(GetRegRaw(1), size)}"
                + $":dstplace-{CopyPlaceDetail(dst, size)}");
            return false;
        }
        var (srcType, srcValue) = source.Value;
        if (dst is StackAddrPlaceholder dstSp)
        {
            CilLocalVariable dstLocal;
            if (TryFindStackStruct(dstSp.Key, out var dstStart, out var dstEntry))
            {
                if (dstStart == dstSp.Key
                    && !SignatureComparer.Default.Equals(dstEntry.Type, srcType)
                    && _mem.ValueSize(dstEntry.Type) > size
                    && FirstFieldPlace(new LocalExpr(dstEntry.Local), dstEntry.Type, size) is { } dstField
                    && SignatureComparer.Default.Equals(dstField.Type, srcType)
                    && _mem.Store(ctx, new AddressExpr(dstField.Value), null, 1, 0, size, srcValue))
                {
                    Elided++;
                    ClobberVolatiles();
                    _regs[0] = dst;
                    Counter($"arm64-copy:{name}-parent-field-dst");
                    return true;
                }
                if (dstStart != dstSp.Key
                    || !SignatureComparer.Default.Equals(dstEntry.Type, srcType))
                {
                    Counter($"arm64-copy-decline:{name}:dst-bound-other");
                    return false;
                }
                dstLocal = dstEntry.Local;
            }
            else
            {
                dstLocal = NewLocal(srcType);
                ClearSlotRange(dstSp.Key, size);
                _stackStructs[dstSp.Key] = (dstLocal, srcType, size);
            }
            Elided++;
            Expr.EmitAs(ctx, srcValue, srcType);
            ctx.IL.Add(CilOpCodes.Stloc, dstLocal);
            _copiedStructSources[dstSp.Key] = srcValue;
            ClobberVolatiles();
            _regs[0] = dst;
            Counter($"arm64-copy:{name}-struct-stack");
            return true;
        }
        if (dstAddress is { Target: { Type: { } dstType } }
            && SignatureComparer.Default.Equals(dstType, srcType)
            && _mem.Store(ctx, dstAddress, null, 1, 0, size, srcValue))
        {
            Elided++;
            ClobberVolatiles();
            _regs[0] = dst;
            Counter($"arm64-copy:{name}-struct-address");
            return true;
        }
        // The destination register itself carries a struct local
        // whose address was taken: the copy is that local's
        // assignment, with the source already proven above.
        if (dst is LocalExpr { Type: { } localType } dstLocalExpr
            && Expr.KindOf(localType) == ValueKind.Struct
            && SignatureComparer.Default.Equals(localType, srcType))
        {
            Elided++;
            Expr.EmitAs(ctx, srcValue, srcType);
            ctx.IL.Add(CilOpCodes.Stloc, dstLocalExpr.Local);
            ClobberVolatiles();
            _regs[0] = dst;
            Counter($"arm64-copy:{name}-struct-local");
            return true;
        }
        if (dst is LocalExpr or ArgExpr
            && dst.Type is ByReferenceTypeSignature { BaseType: { } dstByRefType }
            && SignatureComparer.Default.Equals(dstByRefType, srcType))
        {
            Elided++;
            dst.Emit(ctx);
            Expr.EmitAs(ctx, srcValue, srcType);
            ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(srcType));
            ClobberVolatiles();
            _regs[0] = dst;
            Counter($"arm64-copy:{name}-byref-struct-dst");
            return true;
        }
        Counter($"arm64-copy-decline:{name}:dst-{ExprForm(dst)}:size{size}"
            + (dstAddress is { Target: { Type: { } resolvedType } }
                ? $":resolved-size{_mem.ValueSize(resolvedType)}:same{(SignatureComparer.Default.Equals(resolvedType, srcType) ? "yes" : "no")}"
                : ":resolved-no"));
        return false;
    }

    // The struct field at offset zero of exactly the copied size
    // inside a larger bound struct, when the layout proves one.
    private (TypeSignature Type, Expr Value)? FirstFieldPlace(Expr structValue, TypeSignature type, int size)
    {
        var td = _mem.TypeDefOf(type);
        if (td < 0) return null;
        (TypeSignature Type, Expr Value)? found = null;
        foreach (var f in _mem.FieldsOf(td, type))
        {
            if (f.IsStatic || f.Offset + size > _mem.ValueSize(type)) continue;
            var fType = _mem.FieldType(f, type);
            if (Expr.KindOf(fType) != ValueKind.Struct
                || !IsExactStructCopySize(size, _mem.ValueSize(fType)))
                continue;
            if (_mem.StructField(structValue, td, f.Offset, desiredSize: size, stopAtExactField: true)
                    is not FieldExpr field)
                continue;
            if (found is not null)
            {
                Counter($"arm64-copy-decline:parent-field:ambiguous:copy{size}");
                return null;
            }
            found = (fType, field);
        }
        if (found is null)
            Counter($"arm64-copy-decline:parent-field:none:copy{size}");
        return found;
    }

    private AddressExpr? TryFieldAddressArithmetic(BinaryExpr expr)
    {
        Expr? baseExpr = null;
        long disp = 0;
        if (expr.Right is ConstExpr rightConst)
        {
            baseExpr = expr.Left;
            disp = expr.Op.Code == CilCode.Sub ? -rightConst.Value : rightConst.Value;
        }
        else if (expr.Op.Code == CilCode.Add && expr.Left is ConstExpr leftConst)
        {
            baseExpr = expr.Right;
            disp = leftConst.Value;
        }
        if (baseExpr is null || disp == 0 || baseExpr.Type is null
            || baseExpr.Type is SzArrayTypeSignature
            || Expr.KindOf(baseExpr.Type) != ValueKind.Ref)
            return null;
        return _mem.ResolveFieldAddress(baseExpr, disp);
    }

    // Array element address through a byte-offset induction local:
    // array + local +/- constant, where the local's native register
    // starts at a proven constant and only moves by whole elements.
    // The index is then exact division, never a guessed quotient.
    private AddressExpr? TryArrayByteOffsetPlace(Expr expr)
    {
        Expr? array = null;
        LocalExpr? offsetLocal = null;
        long delta = 0;
        bool Parse(Expr e, long sign)
        {
            switch (e)
            {
                case BinaryExpr { Op.Code: CilCode.Add } add:
                    return Parse(add.Left, sign) && Parse(add.Right, sign);
                case BinaryExpr { Op.Code: CilCode.Sub } sub when sign > 0:
                    return Parse(sub.Left, sign) && Parse(sub.Right, -sign);
                case ConstExpr c:
                    delta += sign * c.Value;
                    return true;
                case LocalExpr local when offsetLocal is null && sign > 0:
                    offsetLocal = local;
                    return true;
                default:
                    if (array is null && sign > 0 && e.Type is SzArrayTypeSignature)
                    {
                        array = e;
                        return true;
                    }
                    return false;
            }
        }
        if (!Parse(expr, 1) || array?.Type is not SzArrayTypeSignature sz
            || offsetLocal is null || Expr.KindOf(sz.BaseType) != ValueKind.Struct)
            return null;
        var elemSize = _mem.ValueSize(sz.BaseType);
        if (elemSize <= 0) return null;
        if (!TryNativeCongruenceLocal(offsetLocal, elemSize, out var initial, out var reason))
        {
            Counter($"arm64-copy-decline:byte-offset:{reason}");
            return null;
        }
        var adjust = delta - _mem.ArrayDataOffset;
        if ((initial + adjust) % elemSize != 0)
        {
            Counter("arm64-copy-decline:byte-offset:congruence");
            return null;
        }
        Expr index = adjust == 0
            ? new BinaryExpr(CilOpCodes.Div, offsetLocal, new ConstExpr(elemSize, ValueKind.I4), ValueKind.I4)
            : new BinaryExpr(CilOpCodes.Div,
                new BinaryExpr(CilOpCodes.Add, offsetLocal, new ConstExpr(adjust, ValueKind.I8), ValueKind.I8),
                new ConstExpr(elemSize, ValueKind.I4), ValueKind.I4);
        Counter("arm64-copy:array-byte-offset");
        return new AddressExpr(new ArrayElementExpr(array, index, sz.BaseType));
    }

    // Zeroing a field run: every field in the run gets its default,
    // and the run must tile the copied range exactly at its end.
    private bool TryEmitFieldRunMemset(EmitContext ctx, AddressExpr dstAddress, int size)
    {
        if (dstAddress.Target is not FieldExpr field || field.Instance.Type is not { } instType)
            return false;
        var instance = field.Instance;
        if (instance is not (ArgExpr or LocalExpr or FieldExpr or StaticFieldExpr
                or ArrayElementExpr or ThisStructExpr or IndirectStructExpr))
            return false;
        var td = _mem.TypeDefOf(instType);
        if (td < 0) return false;
        var fields = _mem.FieldsOf(td, instType).Where(f => !f.IsStatic)
            .OrderBy(f => f.Offset).ToList();
        var startFound = fields.Where(f =>
            _sym.Metadata.GetString(_sym.Metadata.Fields[f.FieldIndex].NameIndex)
                == field.Field.Name?.ToString()).Cast<ResolvedField?>().FirstOrDefault();
        if (startFound is not { } start) return false;
        var run = new List<(ResolvedField Field, TypeSignature Type, IFieldDescriptor Ref)>();
        var cursor = start.Offset;
        foreach (var f in fields.Where(f => f.Offset >= start.Offset))
        {
            if (f.Offset < cursor) return false; // overlapping layout
            if (f.Offset >= start.Offset + size) break;
            var fType = _mem.FieldType(f, instType);
            var fSize = Math.Max(1, _mem.ValueSize(fType));
            if (f.Offset + fSize > start.Offset + size) return false; // straddles the end
            if (_mem.FieldRef(f) is not { } fRef) return false;
            run.Add((f, fType, fRef));
            cursor = f.Offset + fSize;
        }
        if (run.Count < 2 || cursor != start.Offset + size) return false;
        foreach (var (_, fType, fRef) in run)
        {
            var place = new FieldExpr(instance, fRef, fType);
            if (Expr.KindOf(fType) == ValueKind.Struct || fType is GenericParameterSignature)
            {
                new AddressExpr(place).Emit(ctx);
                ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(fType));
            }
            else
            {
                EmitFieldInstance(ctx, instance);
                if (Expr.KindOf(fType) == ValueKind.Ref)
                    ctx.IL.Add(CilOpCodes.Ldnull);
                else
                    Expr.EmitAs(ctx, new ConstExpr(0, ValueKind.I4), fType);
                ctx.IL.Add(CilOpCodes.Stfld, fRef);
            }
        }
        return true;
    }

    private static void EmitFieldInstance(EmitContext ctx, Expr instance)
    {
        switch (instance)
        {
            case LocalExpr { Kind: ValueKind.Struct } local:
                ctx.IL.Add(CilOpCodes.Ldloca, local.Local);
                break;
            case ArgExpr { Kind: ValueKind.Struct } arg:
                ctx.IL.Add(CilOpCodes.Ldarga, arg.Parameter);
                break;
            case ThisStructExpr:
                ctx.IL.Add(CilOpCodes.Ldarg_0);
                break;
            case IndirectStructExpr indirect:
                indirect.Address.Emit(ctx);
                break;
            default:
                instance.Emit(ctx);
                break;
        }
    }

    internal static GenericParameterSignature? GenericParamOf(TypeSignature? type) => type switch
    {
        GenericParameterSignature gp => gp,
        ByReferenceTypeSignature { BaseType: GenericParameterSignature gp } => gp,
        _ => null,
    };

    private GenericParameterSignature? SingleGenericParameter()
    {
        var typeParams = _method.DeclaringType?.GenericParameters.Count ?? 0;
        var methodParams = _method.GenericParameters.Count;
        if (typeParams + methodParams != 1) return null;
        return typeParams == 1
            ? new GenericParameterSignature(GenericParameterType.Type, 0)
            : new GenericParameterSignature(GenericParameterType.Method, 0);
    }

    // A generic-parameter place: an argument of type T or ref T, or
    // a stack buffer the copy binds to T. The value emission and
    // store are the managed assignment forms for that place.
    private bool TryEmitGenericParamCopy(EmitContext ctx, string name, Expr dst, Expr src, int size)
    {
        if (size <= 8) return false;
        var srcParam = src switch
        {
            ArgExpr srcArg => GenericParamOf(srcArg.Type),
            LocalExpr srcLocal => GenericParamOf(srcLocal.Type),
            StackAddrPlaceholder srcSp when TryFindStackStruct(srcSp.Key, out _, out var srcEntry)
                => GenericParamOf(srcEntry.Type),
            _ => null,
        };
        var dstParam = dst switch
        {
            ArgExpr dstArg => GenericParamOf(dstArg.Type),
            LocalExpr dstLocal => GenericParamOf(dstLocal.Type),
            _ => null,
        };
        if (srcParam is null && dstParam is null) return false;
        if (srcParam is not null && dstParam is not null
            && !SignatureComparer.Default.Equals(srcParam, dstParam))
            return false;
        var param = (srcParam ?? dstParam)!;
        // Validate both places before emitting anything.
        bool PlaceOk(Expr e, bool isDst) => e switch
        {
            ArgExpr arg => GenericParamOf(arg.Type) is { } gp
                && SignatureComparer.Default.Equals(gp, param),
            LocalExpr local => GenericParamOf(local.Type) is { } gp
                && SignatureComparer.Default.Equals(gp, param),
            StackAddrPlaceholder sp when isDst => !TryFindStackStruct(sp.Key, out _, out _)
                || TryFindStackStruct(sp.Key, out var s, out var entry)
                    && s == sp.Key && SignatureComparer.Default.Equals(entry.Type, param),
            StackAddrPlaceholder sp => TryFindStackStruct(sp.Key, out var s, out var entry)
                && s == sp.Key && SignatureComparer.Default.Equals(entry.Type, param),
            _ => false,
        };
        if (!PlaceOk(src, false) || !PlaceOk(dst, true)) return false;

        void EmitSrc()
        {
            switch (src)
            {
                case ArgExpr { Type: ByReferenceTypeSignature } arg:
                    ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                    ctx.IL.Add(CilOpCodes.Ldobj, Expr.TypeToken(param));
                    break;
                case ArgExpr arg:
                    ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                    break;
                case StackAddrPlaceholder sp:
                    TryFindStackStruct(sp.Key, out _, out var entry);
                    ctx.IL.Add(CilOpCodes.Ldloc, entry.Local);
                    break;
                case LocalExpr { Type: ByReferenceTypeSignature } local:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    ctx.IL.Add(CilOpCodes.Ldobj, Expr.TypeToken(param));
                    break;
                case LocalExpr local:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    break;
            }
        }
        switch (dst)
        {
            case ArgExpr { Type: ByReferenceTypeSignature } arg:
                ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(param));
                break;
            case ArgExpr arg:
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Starg, arg.Parameter);
                break;
            case LocalExpr { Type: ByReferenceTypeSignature } local:
                ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(param));
                break;
            case LocalExpr local:
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Stloc, local.Local);
                break;
            case StackAddrPlaceholder sp:
            {
                CilLocalVariable local;
                if (TryFindStackStruct(sp.Key, out _, out var entry))
                    local = entry.Local;
                else
                {
                    local = NewLocal(param);
                    ClearSlotRange(sp.Key, size);
                    _stackStructs[sp.Key] = (local, param, size);
                }
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Stloc, local);
                break;
            }
            default:
                return false;
        }
        Elided++;
        ClobberVolatiles();
        _regs[0] = dst;
        Counter($"arm64-copy:{name}-generic-param");
        return true;
    }

    // The size form class of a klass-size value. A descriptor
    // marker carries which type it sizes (its type usage and any
    // resolved generic parameter), and that identity is part of
    // the class: two parameters' sizes at the same stack slot are
    // different buffers, not one buffer of either type.
    internal static string? SizeClassOf(Expr expr) => expr switch
    {
        MarkerExpr marker => $"marker-{marker.Marker}"
            + (marker.Usage is { } usage ? $"-u{usage.Kind}-{usage.Index}" : "")
            + (marker.ResolvedType is GenericParameterSignature gp
                ? $"-p{gp.ParameterType}-{gp.Index}" : ""),
        NativeExpr => "native",
        LocalExpr => "local",
        _ => null,
    };

    // The size value a dynamic stack buffer expression aligns, or
    // null when the expression is not that buffer form.
    internal static Expr? DynamicBufferSizeLike(Expr expr) =>
        expr is BinaryExpr { Op.Code: CilCode.Sub, Left: StackAddrPlaceholder,
                Right: BinaryExpr { Op.Code: CilCode.And, Left: BinaryExpr { Op.Code: CilCode.Add,
                    Left: var sizeLike, Right: ConstExpr { Value: 15 } },
                    Right: ConstExpr } }
            ? sizeLike
            : null;

    // The identity of a dynamic stack buffer expression:
    // stack placeholder minus the aligned klass-size form. The size
    // form class is part of the identity; a different size form is
    // a different buffer.
    internal static string? DynamicBufferKey(Expr expr)
    {
        if (expr is not BinaryExpr { Op.Code: CilCode.Sub, Left: StackAddrPlaceholder stack }
            || DynamicBufferSizeLike(expr) is not { } sizeLike
            || SizeClassOf(sizeLike) is not { } sizeClass)
            return null;
        return $"{stack.Key}:{sizeClass}";
    }

    private bool TryDynamicBufferLocal(Expr expr, out CilLocalVariable local, out TypeSignature? type)
    {
        local = null!;
        type = null;
        if (DynamicBufferKey(expr) is { } key
            && _dynamicBuffers.TryGetValue(key, out var bound))
        {
            local = bound.Local;
            type = bound.Type;
            return true;
        }
        return false;
    }

    // Diagnostic form of a type for shape counters: generic
    // parameter positions and composition only, never a name.
    private static string TypeFormForCounter(TypeSignature? type) => type switch
    {
        null => "none",
        GenericParameterSignature gp => $"param-{gp.ParameterType}-{gp.Index}",
        GenericInstanceTypeSignature gi =>
            $"genericinst[{string.Join(",", gi.TypeArguments.Select(TypeFormForCounter))}]",
        ByReferenceTypeSignature br => $"byref({TypeFormForCounter(br.BaseType)})",
        SzArrayTypeSignature arr => $"array({TypeFormForCounter(arr.BaseType)})",
        { IsValueType: true } => "value",
        _ => "class",
    };

    // The generic parameter a stack-slot-size marker sizes, when
    // the descriptor it was loaded through names that parameter
    // in this method's own generic context. The marker chain must
    // reach the entry method info: a size loaded through another
    // generic context (a callee's, say) numbers its parameters in
    // that context, and a position that happens to exist here is
    // not identity. A resolved type or the type usage's template
    // naming a parameter outside the scope in force declines.
    private GenericParameterSignature? GenericParamFromSizeMarker(Expr? expr)
    {
        if (expr is not MarkerExpr { Marker: MarkerKind.StackSlotSize } sizeMarker)
            return null;
        var reachesEntry = false;
        for (Expr? cursor = sizeMarker; cursor is MarkerExpr marker;
             cursor = marker.Origin ?? marker.Base)
        {
            // The entry method-info marker names this method; a
            // generic-context slot loaded through it numbers its
            // parameters in this method's context.
            if (marker is { Marker: MarkerKind.MethodInfo, Usage: null }
                && marker.Index == _shape.MethodIndex)
            { reachesEntry = true; break; }
            if (marker.Origin is { Marker: MarkerKind.MethodInfo, Usage: null } origin
                && origin.Index == _shape.MethodIndex)
            { reachesEntry = true; break; }
        }
        if (!reachesEntry)
        {
            Counter("arm64-copy-decline:generic-size-marker:no-entry-origin");
            return null;
        }
        var template = sizeMarker.ResolvedType
            ?? (sizeMarker.Base as MarkerExpr)?.ResolvedType
            ?? (sizeMarker.Usage is { Kind: MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType } usage
                ? _stubs.ToSig(_module, usage.Index)
                : null);
        if (template is not GenericParameterSignature param)
        {
            Counter($"arm64-copy-decline:generic-size-marker:template-{TypeFormForCounter(template)}");
            return null;
        }
        var inScope = param.ParameterType == GenericParameterType.Type
            ? param.Index < (_method.DeclaringType?.GenericParameters.Count ?? 0)
            : param.Index < _method.GenericParameters.Count;
        if (!inScope)
        {
            Counter("arm64-copy-decline:generic-size-marker:out-of-scope");
            return null;
        }
        Counter("arm64-copy:generic-size-marker-param");
        return param;
    }

    // A klass-size copy into a dynamic stack buffer: the buffer is
    // a local of the generic parameter type the source proves, the
    // size marker names, or (for a zeroing with no other identity)
    // the single generic parameter in scope. The size expression
    // itself is never trusted as a number; it only has to be the
    // same size form the buffer allocation aligns, and every
    // identity leg that names a parameter must agree.
    private bool TryEmitGenericDynamicCopy(EmitContext ctx, string name, Expr dst, Expr src, Expr sizeExpr)
    {
        var dstKey = DynamicBufferKey(dst);
        var srcKey = DynamicBufferKey(src);
        // A buffer address carried through a join local arrives as
        // a by-reference parameter local (or an untyped pointer
        // local the size marker identifies), with no buffer
        // expression left on either side.
        var placeParamKnown = GenericParamOf(dst.Type) is not null
            || GenericParamOf(src.Type) is not null
            || (dst is AddressExpr { Target: LocalExpr addrDst }
                && GenericParamOf(addrDst.Type) is not null)
            || GenericParamFromSizeMarker(sizeExpr) is not null;
        if (dstKey is null && srcKey is null && !placeParamKnown)
        {
            Counter($"arm64-copy-decline:{name}:generic-no-buffer:dst-{ExprForm(dst)}:src-{ExprForm(src)}");
            return false;
        }
        // The copy size must be the buffer's size form.
        var sizeClass = SizeClassOf(sizeExpr);
        if (sizeClass is null
            || (dstKey is not null && !dstKey.EndsWith(sizeClass, StringComparison.Ordinal))
            || (srcKey is not null && !srcKey.EndsWith(sizeClass, StringComparison.Ordinal)))
        {
            Counter($"arm64-copy-decline:{name}:generic-size-form");
            return false;
        }
        TypeSignature? param = null;
        if (src is ArgExpr srcArg) param = GenericParamOf(srcArg.Type);
        else if (src is LocalExpr srcLocal) param = GenericParamOf(srcLocal.Type);
        else if (src is AddressExpr { Target: LocalExpr srcAddrLocal })
            param = srcAddrLocal.Type as GenericParameterSignature;
        else if (srcKey is not null && _dynamicBuffers.TryGetValue(srcKey, out var srcBound))
            param = srcBound.Type;
        // The size marker itself names the parameter it sizes,
        // which is what separates the parameters of a multi-
        // parameter context. The buffer allocation's size form
        // carries the same marker when the copy size was spilled
        // to a local or lost its identity on the way.
        var sizeParam = GenericParamFromSizeMarker(sizeExpr)
            ?? GenericParamFromSizeMarker(DynamicBufferSizeLike(dst))
            ?? GenericParamFromSizeMarker(DynamicBufferSizeLike(src));
        if (param is not null && sizeParam is not null
            && !SignatureComparer.Default.Equals(param, sizeParam))
        {
            Counter("arm64-copy-decline:generic-size-marker:disagrees-with-source");
            return false;
        }
        param ??= sizeParam;
        // With exactly one generic parameter in scope, the
        // klass-size copy is that parameter's copy: a pointer-sized
        // source local is a ref T place, and a memset zeroes T.
        // More than one parameter with no size-marker identity
        // leaves the identity ambiguous.
        var srcPointer = false;
        if (name == "memset")
        {
            if (src is not ConstExpr { Value: 0 }) return false;
            param ??= SingleGenericParameter();
        }
        else if (src is LocalExpr { Type: null or CorLibTypeSignature } srcPtr
            && Expr.KindOf(srcPtr.Type) is ValueKind.I8 or ValueKind.Native
            && GenericParamOf(srcPtr.Type) is null)
        {
            param ??= SingleGenericParameter();
            srcPointer = param is not null;
        }
        if (param is null)
        {
            Counter($"arm64-copy-decline:{name}:generic-no-type:src-{ExprForm(src)}");
            return false;
        }
        if (dstKey is not null && _dynamicBuffers.TryGetValue(dstKey, out var dstBound)
            && !SignatureComparer.Default.Equals(dstBound.Type, param))
            return false;
        // Validate the destination place before emitting.
        var dstIsBuffer = dstKey is not null;
        var dstPlaceParam = dst switch
        {
            ArgExpr dstArg => GenericParamOf(dstArg.Type),
            LocalExpr dstLocal => GenericParamOf(dstLocal.Type),
            // Address of a parameter local is that parameter's
            // place; address of a by-reference local is the slot
            // holding the pointer, not the parameter value.
            AddressExpr { Target: LocalExpr addrLocal } =>
                addrLocal.Type as GenericParameterSignature,
            _ => null,
        };
        // An untyped pointer local is a ref T place under the same
        // standard as an untyped pointer source: the klass-size
        // form and the parameter identity together name the place.
        var dstPointer = !dstIsBuffer && dstPlaceParam is null
            && dst is LocalExpr { Type: null or CorLibTypeSignature } dstPtr
            && Expr.KindOf(dstPtr.Type) is ValueKind.I8 or ValueKind.Native;
        if (!dstIsBuffer && !dstPointer && (dstPlaceParam is null
                || !SignatureComparer.Default.Equals(dstPlaceParam, param)))
        {
            Counter($"arm64-copy-decline:{name}:generic-dst-place:dst-{ExprForm(dst)}");
            return false;
        }
        if (name == "memset" && !dstIsBuffer && dst is not LocalExpr
                and not AddressExpr { Target: LocalExpr })
            return false;
        if (name != "memset" && srcKey is null && src is not ArgExpr and not LocalExpr
                and not AddressExpr { Target: LocalExpr })
            return false;
        // The source place must name the same parameter (or be an
        // untyped pointer local under the standard above); a typed
        // place of another type is not this parameter's value,
        // however the size marker names the copy.
        var srcPlaceParam = src switch
        {
            AddressExpr { Target: LocalExpr srcAddr } =>
                srcAddr.Type as GenericParameterSignature,
            _ => GenericParamOf(src.Type),
        };
        if (name != "memset" && srcKey is null && !srcPointer
            && (srcPlaceParam is null
                || !SignatureComparer.Default.Equals(srcPlaceParam, param)))
        {
            Counter($"arm64-copy-decline:{name}:generic-src-place:src-{ExprForm(src)}");
            return false;
        }
        // An unbound source buffer was populated by stores this
        // proof does not see; reading a fresh local would hide
        // them. Only a buffer an earlier proven copy bound is a
        // source place.
        if (name != "memset" && srcKey is not null && !_dynamicBuffers.ContainsKey(srcKey))
        {
            Counter($"arm64-copy-decline:{name}:generic-src-buffer-unbound");
            return false;
        }

        CilLocalVariable? bufferLocal = null;
        if (dstIsBuffer)
        {
            bufferLocal = _dynamicBuffers.TryGetValue(dstKey!, out var existing)
                ? existing.Local
                : NewLocal(param);
            _dynamicBuffers[dstKey!] = (bufferLocal, param);
        }
        void EmitSrc()
        {
            switch (src)
            {
                case ArgExpr { Type: ByReferenceTypeSignature } arg:
                    ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                    ctx.IL.Add(CilOpCodes.Ldobj, Expr.TypeToken(param));
                    break;
                case ArgExpr arg:
                    ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                    break;
                case LocalExpr { Type: ByReferenceTypeSignature } local:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    ctx.IL.Add(CilOpCodes.Ldobj, Expr.TypeToken(param));
                    break;
                case LocalExpr local:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    if (srcPointer)
                        ctx.IL.Add(CilOpCodes.Ldobj, Expr.TypeToken(param));
                    break;
                case AddressExpr { Target: LocalExpr addrLocal }:
                    ctx.IL.Add(CilOpCodes.Ldloc, addrLocal.Local);
                    break;
                default:
                    ctx.IL.Add(CilOpCodes.Ldloc, _dynamicBuffers[srcKey!].Local);
                    break;
            }
        }
        if (name == "memset")
        {
            switch (dst)
            {
                case LocalExpr { Type: ByReferenceTypeSignature } local:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    break;
                case LocalExpr local when dstPointer:
                    ctx.IL.Add(CilOpCodes.Ldloc, local.Local);
                    break;
                case LocalExpr local:
                    ctx.IL.Add(CilOpCodes.Ldloca, local.Local);
                    break;
                case AddressExpr { Target: LocalExpr addrLocal }:
                    ctx.IL.Add(CilOpCodes.Ldloca, addrLocal.Local);
                    break;
                default:
                    ctx.IL.Add(CilOpCodes.Ldloca, bufferLocal!);
                    break;
            }
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(param));
        }
        else if (dstIsBuffer)
        {
            EmitSrc();
            ctx.IL.Add(CilOpCodes.Stloc, bufferLocal!);
        }
        else if (dst is ArgExpr arg)
        {
            if (arg.Type is ByReferenceTypeSignature)
            {
                ctx.IL.Add(CilOpCodes.Ldarg, arg.Parameter);
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(param));
            }
            else
            {
                EmitSrc();
                ctx.IL.Add(CilOpCodes.Starg, arg.Parameter);
            }
        }
        else if (dst is LocalExpr { Type: ByReferenceTypeSignature } byRefLocal)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, byRefLocal.Local);
            EmitSrc();
            ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(param));
        }
        else if (dst is LocalExpr ptrLocal && dstPointer)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, ptrLocal.Local);
            EmitSrc();
            ctx.IL.Add(CilOpCodes.Stobj, Expr.TypeToken(param));
        }
        else if (dst is LocalExpr valueLocal)
        {
            EmitSrc();
            ctx.IL.Add(CilOpCodes.Stloc, valueLocal.Local);
        }
        else if (dst is AddressExpr { Target: LocalExpr addrLocal })
        {
            EmitSrc();
            ctx.IL.Add(CilOpCodes.Stloc, addrLocal.Local);
        }
        Elided++;
        ClobberVolatiles();
        if (dstIsBuffer)
        {
            var address = new AddressExpr(new LocalExpr(bufferLocal!));
            foreach (var reg in _regs.Keys.ToList())
                if (SameValue(_regs[reg], dst)) _regs[reg] = address;
            foreach (var slot in _slots.Keys.ToList())
                if (SameValue(_slots[slot], dst)) _slots[slot] = address;
            _regs[0] = address;
        }
        else
            _regs[0] = dst;
        Counter($"arm64-copy:{name}-generic-dynamic");
        return true;
    }

    // The struct type a stack buffer's held field stores prove:
    // exactly one value type of the copied size whose field layout
    // matches every typed store at a field start, with at least
    // four matching field starts. Ambiguity declines.
    private TypeSignature? SlotContentStructType(long key, int size)
    {
        var held = _slots.Where(kv => kv.Key >= key && kv.Key < key + size)
            .ToDictionary(kv => (int)(kv.Key - key), kv => kv.Value);
        if (held.Count < 8) return null;
        TypeSignature? best = null;
        var sizeCandidates = 0;
        var bestMatches = 0;
        var secondMatches = 0;
        var candidates = 0;
        var maxMatches = 0;
        var mismatched = 0;
        for (var td = 0; td < _sym.Metadata.TypeDefinitions.Length; td++)
        {
            if (!_sym.Metadata.TypeDefinitions[td].IsValueType) continue;
            if (_sym.Registration.GetValueTypeSize(td) != size) continue;
            sizeCandidates++;
            if (_stubs.GetTypeDef(td)?.ToTypeSignature(true) is not { } sig) continue;
            if (sig is GenericInstanceTypeSignature) continue;
            var matches = 0;
            var mismatch = false;
            foreach (var f in _mem.FieldsOf(td, sig))
            {
                if (f.IsStatic || !held.TryGetValue(f.Offset, out var heldValue)) continue;
                var fType = _mem.FieldType(f, sig);
                if (heldValue.Type is not null
                    && SignatureComparer.Default.Equals(heldValue.Type, fType))
                    matches++;
                else if (Expr.KindOf(fType) == ValueKind.Ref
                    && heldValue.Kind is ValueKind.Ref or ValueKind.I8)
                    matches++;
                else if (Expr.KindOf(fType) == heldValue.Kind
                    && heldValue.Kind is ValueKind.R4 or ValueKind.R8 or ValueKind.I4)
                    matches++;
                else
                {
                    mismatch = true;
                    break;
                }
            }
            maxMatches = Math.Max(maxMatches, matches);
            if (mismatch) mismatched++;
            if (mismatch || matches < 4) continue;
            candidates++;
            if (matches > bestMatches)
            {
                secondMatches = bestMatches;
                bestMatches = matches;
                best = sig;
            }
            else if (matches > secondMatches)
                secondMatches = matches;
        }
        Counter($"arm64-copy:slot-content:sizecandidates{Math.Min(sizeCandidates, 99)}"
            + $":candidates{Math.Min(candidates, 9)}"
            + $":matches{Math.Min(bestMatches, 9)}:second{Math.Min(secondMatches, 9)}"
            + $":maxmatches{Math.Min(maxMatches, 9)}:mismatched{Math.Min(mismatched, 99)}:size{size}");
        return best is not null && bestMatches > secondMatches ? best : null;
    }

    // Generic expression form for the opt-in shape counters: the
    // expression class, its assigned type class, and for address
    // arithmetic the operand forms and constant offset class. No
    // identifier enters a counter key.
    private string ExprForm(Expr expr)
    {
        var typeClass = expr.Type switch
        {
            null => "untyped",
            { IsValueType: true } => "value",
            SzArrayTypeSignature => "array",
            GenericParameterSignature => "typeparam",
            ByReferenceTypeSignature => "byref",
            _ when expr.Type.FullName == "System.String" => "string",
            _ when expr.Type.FullName == "System.Object" => "object",
            _ => "class",
        };
        var form = $"{expr.GetType().Name}/{expr.Kind}/{typeClass}";
        string OperandForm(Expr operand) => operand switch
        {
            ConstExpr { Value: var v } => v == 0 ? "const0"
                : v is > 0 and <= 0x100 ? $"const{v:x}"
                : v is < 0 and >= -0x100 ? $"constneg{-v:x}"
                : "constlarge",
            BinaryExpr inner => $"{inner.Op.Code.ToString().ToLowerInvariant()}"
                + $"({OperandForm(inner.Left)},{OperandForm(inner.Right)})",
            ConvExpr conv => $"conv({OperandForm(conv.Operand)})",
            LocalExpr localOperand => $"LocalExpr/{LocalProvenance(localOperand.Local)}"
                + $":{(localOperand.Type is SzArrayTypeSignature ? "array"
                : localOperand.Type is { IsValueType: true } ? "value"
                : localOperand.Type is null ? "untyped" : "class")}"
                + $":{LocalStoreForm(localOperand.Local)}",
            ArgExpr argOperand => $"ArgExpr/{(argOperand.Type is GenericParameterSignature ? "typeparam"
                : argOperand.Type is ByReferenceTypeSignature ? "byref" : "plain")}",
            MarkerExpr markerOperand => $"MarkerExpr/{markerOperand.Marker}",
            _ => $"{operand.GetType().Name}/{(operand.Type is SzArrayTypeSignature ? "array"
                : operand.Type is { IsValueType: true } ? "value"
                : operand.Type is null ? "untyped" : "class")}",
        };
        if (expr is BinaryExpr binary)
            form += $"[{binary.Op.Code.ToString().ToLowerInvariant()}"
                + $":{OperandForm(binary.Left)},{OperandForm(binary.Right)}]";
        if (expr is AddressExpr address)
            form += $"[addr:{address.Target.GetType().Name}"
                + $":{(address.Target.Type is { } tt ? Expr.KindOf(tt).ToString() : "untyped")}"
                + $":size{(address.Target.Type is { } ts ? _mem.ValueSize(ts) : -1)}]";
        if (expr is StackAddrPlaceholder stack)
            form += TryFindStackStruct(stack.Key, out var start, out var entry)
                ? $"[stack-struct{(start == stack.Key ? "" : "-interior")}"
                    + $":size{_mem.ValueSize(entry.Type)}]"
                : "[stack-unbound]";
        if (expr is MarkerExpr marker)
            form += $"[marker:{marker.Marker}:base{(marker.Base is null ? "no" : marker.Base.GetType().Name)}"
                + $":usage{(marker.Usage is { } usage ? usage.Kind.ToString() : "no")}]";
        if (expr is NativeExpr nativeExpr)
            form += $"[native:{nativeExpr.Producer ?? "untagged"}"
                + $"{(nativeExpr.ProducerDetail is { } detail ? ":" + detail : "")}]";
        if (expr is LocalExpr localExpr)
            form += $"[local:{LocalProvenance(localExpr.Local)}:{LocalStoreForm(localExpr.Local)}]";
        if (expr is ArgExpr argExpr)
            form += $"[arg:{(argExpr.Type is GenericParameterSignature ? "typeparam"
                : argExpr.Type is ByReferenceTypeSignature ? "byref" : "plain")}]";
        return form;
    }

    // What an unbound stack buffer already holds, and whether a
    // field place's parent layout tiles the copied run exactly:
    // both rank the remaining copy shapes by proven content.
    private string CopyPlaceDetail(Expr expr, int size)
    {
        if (expr is StackAddrPlaceholder stack
            && !TryFindStackStruct(stack.Key, out _, out _))
        {
            var held = _slots.Where(kv => kv.Key >= stack.Key && kv.Key < stack.Key + size)
                .OrderBy(kv => kv.Key).ToList();
            var forms = held.Select(kv => $"{kv.Key - stack.Key}:{kv.Value.GetType().Name}/{kv.Value.Kind}")
                .Take(6);
            return $"slots{held.Count}[{string.Join(",", forms)}]";
        }
        if (expr is AddressExpr { Target: FieldExpr field } && field.Instance.Type is { } instType)
        {
            var td = _mem.TypeDefOf(instType);
            if (td < 0) return "field-parent-unresolved";
            var fields = _mem.FieldsOf(td, instType).Where(f => !f.IsStatic)
                .OrderBy(f => f.Offset).ToList();
            var startFound = fields.Where(f =>
                _sym.Metadata.GetString(_sym.Metadata.Fields[f.FieldIndex].NameIndex)
                    == field.Field.Name?.ToString()).Cast<ResolvedField?>().FirstOrDefault();
            if (startFound is not { } start)
                return "field-parent-nomatch";
            var cursor = start.Offset;
            var run = 0;
            foreach (var f in fields.Where(f => f.Offset >= start.Offset))
            {
                if (f.Offset > cursor) break;
                var fType = _stubs.ToSig(_module, _sym.Metadata.Fields[f.FieldIndex].TypeIndex);
                cursor = Math.Max(cursor, f.Offset + Math.Max(1, _mem.ValueSize(fType)));
                run++;
                if (cursor - start.Offset >= size) break;
            }
            return $"field-run{run}:cover{cursor - start.Offset}:size{size}"
                + $":instsize{_mem.ValueSize(instType)}";
        }
        return "none";
    }

    private string LocalProvenance(CilLocalVariable local)
    {
        if (_joinLocals.Values.Contains(local)) return "join";
        if (_spillLocals.Values.Contains(local)) return "spill";
        if (_entryLocals.Values.Any(m => m.Values.Contains(local))) return "entry";
        if (_derefedRefLocals.Contains(local)) return "derefed-ref";
        if (_byRefOffsetBias.ContainsKey(local)) return "byref-bias";
        if (_gotLocals.Contains(local)) return "got";
        if (_stackStructs.Values.Any(e => e.Local == local)) return "stack-struct";
        if (_flagJoinLocals.Values.Contains(local)) return "flag-join";
        if (_bufferAddressLocals.Values.Contains(local)) return "buffer-address";
        if (_dynamicBuffers.Values.Any(e => e.Local == local)) return "dynamic-buffer";
        if (_spillFloatPairs.Values.Any(p => p.Lo == local || p.Hi == local)
            || _entryFloatPairs.Values.Any(m => m.Values.Any(p => p.Lo == local || p.Hi == local)))
            return "float-pair";
        if (_spillFloat4s.Values.Any(q => q.L0 == local || q.L1 == local || q.L2 == local || q.L3 == local)
            || _entryFloat4s.Values.Any(m => m.Values.Any(q => q.L0 == local || q.L1 == local || q.L2 == local || q.L3 == local)))
            return "float-quad";
        if (_retBuf == local) return "retbuf";
        if (_callNativeResultLocals.Contains(local)) return "callnative-result";
        return "other";
    }

    // The stores to a local emitted so far, classified by producer
    // form only: constant (with value class), self-copy, or other.
    // A future block can still store to the local, so this ranks a
    // const-store proof; it does not by itself prove one.
    private string LocalStoreForm(CilLocalVariable local)
    {
        var consts = 0;
        var self = 0;
        var other = 0;
        var addrTaken = 0;
        long? constValue = null;
        var agree = true;
        var instructions = _body.Instructions;
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (ins.Operand is not CilLocalVariable operand || operand != local) continue;
            if (ins.OpCode.Code == CilCode.Ldloca) { addrTaken++; continue; }
            if (ins.OpCode.Code != CilCode.Stloc) continue;
            var producer = i > 0 ? instructions[i - 1] : null;
            if (producer is not null && producer.OpCode.Code is CilCode.Conv_I8 or CilCode.Conv_U8
                    or CilCode.Conv_I4 or CilCode.Conv_U4 or CilCode.Conv_I or CilCode.Conv_U
                && i > 1)
                producer = instructions[i - 2];
            switch (producer?.OpCode.Code)
            {
                case CilCode.Ldc_I4 or CilCode.Ldc_I8 when producer.Operand is int or long:
                    var v = Convert.ToInt64(producer.Operand);
                    consts++;
                    if (constValue is null) constValue = v;
                    else if (constValue != v) agree = false;
                    break;
                case CilCode.Ldloc when producer.Operand is CilLocalVariable srcLocal && srcLocal == local:
                    self++;
                    break;
                default:
                    other++;
                    break;
            }
        }
        return $"stores-c{consts}{(constValue is { } cv && cv is > 0 and <= 0x400 ? cv.ToString() : "")}"
            + $"{(agree ? "" : "-disagree")}-s{self}-o{other}-a{addrTaken}";
    }

    // The opcode classes producing the stores to a local emitted
    // so far (conversions skipped): whether an unregistered local
    // holds a call result, a field load, another local, or an
    // arithmetic value decides which provenance proof could ever
    // name it. Opcodes only, never operand names.
    private string LocalStoreProducerForm(CilLocalVariable local)
    {
        var forms = new SortedSet<string>();
        var instructions = _body.Instructions;
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (ins.Operand is not CilLocalVariable operand || operand != local
                || ins.OpCode.Code != CilCode.Stloc)
                continue;
            var j = i - 1;
            while (j >= 0 && instructions[j].OpCode.Code is CilCode.Conv_I8 or CilCode.Conv_U8
                   or CilCode.Conv_I4 or CilCode.Conv_U4 or CilCode.Conv_I or CilCode.Conv_U
                   or CilCode.Conv_R4 or CilCode.Conv_R8)
                j--;
            forms.Add(j < 0 ? "none" : instructions[j].OpCode.Code.ToString().ToLowerInvariant());
        }
        return forms.Count == 0 ? "nostore" : string.Join("+", forms);
    }

    /// <summary>
    /// The runtime-call kinds whose identity alone (export name or
    /// anchored implementation kind) plus a proven argument shape
    /// determines the managed form. Every other kind returns
    /// <see cref="Runtime.RuntimeHelperKind.Unknown"/> here: naming
    /// it would not prove an emission, so existing paths own it.
    /// A name and a kind that disagree decline outright — one of
    /// them is not this call's identity.
    /// </summary>
    internal static Runtime.RuntimeHelperKind NamedIdentityKind(string? name,
        Runtime.RuntimeHelperKind kind)
    {
        var byName = name switch
        {
            "il2cpp_string_new" or "il2cpp_string_new_wrapper" => Runtime.RuntimeHelperKind.StringNew,
            "il2cpp_string_new_len" => Runtime.RuntimeHelperKind.StringNewLength,
            "il2cpp_string_intern" => Runtime.RuntimeHelperKind.StringIntern,
            "il2cpp_type_get_object" => Runtime.RuntimeHelperKind.TypeObject,
            "il2cpp_class_from_type" or "il2cpp_class_from_il2cpp_type"
                => Runtime.RuntimeHelperKind.ClassFromType,
            "il2cpp_monitor_enter" => Runtime.RuntimeHelperKind.MonitorEnter,
            "il2cpp_monitor_exit" => Runtime.RuntimeHelperKind.MonitorExit,
            "il2cpp_value_box" => Runtime.RuntimeHelperKind.Box,
            "il2cpp_object_new" => Runtime.RuntimeHelperKind.ObjectNew,
            _ => Runtime.RuntimeHelperKind.Unknown,
        };
        var byKind = kind is Runtime.RuntimeHelperKind.StringNew
            or Runtime.RuntimeHelperKind.StringNewLength
            or Runtime.RuntimeHelperKind.StringIntern
            or Runtime.RuntimeHelperKind.TypeObject
            or Runtime.RuntimeHelperKind.ClassFromType
            or Runtime.RuntimeHelperKind.MonitorEnter
            or Runtime.RuntimeHelperKind.MonitorExit
            or Runtime.RuntimeHelperKind.Box
            or Runtime.RuntimeHelperKind.ObjectNew
            ? kind : Runtime.RuntimeHelperKind.Unknown;
        if (byName != Runtime.RuntimeHelperKind.Unknown
            && byKind != Runtime.RuntimeHelperKind.Unknown && byName != byKind)
            return Runtime.RuntimeHelperKind.Unknown;
        return byName != Runtime.RuntimeHelperKind.Unknown ? byName : byKind;
    }

    /// <summary>
    /// True when one tracked stack lane can be the value a
    /// descriptor-proven box reads: same stack kind, no wider than
    /// the boxed type (a narrow boolean/char lane rides in a
    /// four-byte register lane), and never a reference lane wearing
    /// a value type's descriptor. A struct lane only proves a
    /// struct field of exactly its size. Anything else declines —
    /// the descriptor names the type, but a mismatched lane is not
    /// that type's value.
    /// </summary>
    internal static bool MarkerBoxLaneCompatible(ValueKind targetKind, int targetSize,
        ValueKind laneKind, int? laneTypeSize, bool laneIsReference)
    {
        if (targetSize is < 1 or > 256) return false;
        if (targetKind == ValueKind.Ref)
            return laneKind == ValueKind.Ref && laneIsReference && laneTypeSize == targetSize;
        if (laneIsReference) return false;
        if (targetKind == ValueKind.Struct)
            return laneKind == ValueKind.Struct && laneTypeSize == targetSize;
        if (laneKind != targetKind) return false;
        return laneTypeSize is null || laneTypeSize <= Math.Max(4, targetSize);
    }

    // Proven-identity emission: the call is a named runtime helper
    // and the argument shape proves the managed value. A string
    // allocation from a proven literal buffer is that literal; a
    // type-object call on a proven descriptor is typeof (or
    // GetType on a proven receiver); class-from-type returns the
    // descriptor marker downstream loads already resolve against.
    // Any other argument shape declines with the shape counted:
    // the identity is known but the value is not, so the call
    // stays visible residue rather than a fabricated literal,
    // type or interned string.
    private bool TryEmitIdentityHelper(EmitContext ctx, Runtime.RuntimeHelperKind kind)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoArm64CallIdentity)) return false;
        var x0 = GetRegRaw(0);
        bool Decline()
        {
            Counter($"arm64-call:identity-decline:kind={kind}:x0{x0.GetType().Name}"
                + $"{(x0 is MarkerExpr m ? "/" + m.Marker : "")}:x1{GetRegRaw(1).GetType().Name}");
            return false;
        }
        void Result(TypeSignature type)
        {
            var local = NewLocal(type);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(local);
            Elided++;
            Counter($"arm64-call:identity:{kind}");
        }
        string? LiteralBuffer(Expr expr) => expr switch
        {
            StringExpr literal => literal.Value,
            ConstExpr { Value: > 0 } address
                when _sym.Registration.Reader.ReadCString((ulong)address.Value) is { } text
                && text.All(c => c is >= ' ' and <= '~') => text,
            _ => null,
        };
        switch (kind)
        {
            case Runtime.RuntimeHelperKind.StringNew:
            {
                if (LiteralBuffer(x0) is not { } literal) return Decline();
                ctx.IL.Add(CilOpCodes.Ldstr, literal);
                Result(_f.String);
                return true;
            }
            case Runtime.RuntimeHelperKind.StringNewLength:
            {
                if (LiteralBuffer(x0) is not { } buffer
                    || GetRegRaw(1) is not ConstExpr { Value: >= 0 } length
                    || length.Value > buffer.Length)
                    return Decline();
                ctx.IL.Add(CilOpCodes.Ldstr, buffer[..(int)length.Value]);
                Result(_f.String);
                return true;
            }
            case Runtime.RuntimeHelperKind.StringIntern:
            {
                if (x0.Kind != ValueKind.Ref || x0 is MarkerExpr or NativeExpr
                    || x0.Type?.FullName != "System.String")
                    return Decline();
                Expr.EmitAs(ctx, x0, _f.String);
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(
                    _f.String.ToTypeDefOrRef(), "Intern",
                    MethodSignature.CreateStatic(_f.String, [_f.String])));
                Result(_f.String);
                return true;
            }
            case Runtime.RuntimeHelperKind.TypeObject:
            {
                var typeRef = _f.CorLibScope.CreateTypeReference("System", "Type");
                var typeSig = typeRef.ToTypeSignature(false);
                if (DescriptorType(x0) is { } reflected)
                {
                    ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(reflected));
                    ctx.IL.Add(CilOpCodes.Call, new MemberReference(typeRef, "GetTypeFromHandle",
                        MethodSignature.CreateStatic(typeSig,
                            [_f.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle")
                                .ToTypeSignature(true)])));
                    Result(typeSig);
                    return true;
                }
                // klass->byval_arg of a proven receiver is its runtime
                // type: GetType, never typeof of the static type.
                if (ByvalArgInner(x0) is MarkerExpr { Marker: MarkerKind.Klass, Base: { } receiver }
                    && receiver.Kind == ValueKind.Ref && receiver is not MarkerExpr)
                {
                    Expr.EmitAs(ctx, receiver, _f.Object);
                    ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference(
                        _f.Object.ToTypeDefOrRef(), "GetType",
                        MethodSignature.CreateInstance(typeSig)));
                    Result(typeSig);
                    return true;
                }
                return Decline();
            }
            case Runtime.RuntimeHelperKind.ClassFromType:
            {
                var marker = x0 switch
                {
                    MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } usage }
                        when _stubs.ToSig(_module, usage.Index) is { } sig
                        && _mem.TypeDefOf(sig) is >= 0 and var def
                        => new MarkerExpr(MarkerKind.TypeInfo, def, $"{sig.FullName}_TypeInfo",
                            usage: new MetadataUsage(0, MetadataUsageKind.TypeInfo, def)),
                    _ => ByvalArgInner(x0) as MarkerExpr,
                };
                if (marker is null) return Decline();
                Elided++;
                ClobberVolatiles();
                _regs[0] = marker;
                Counter($"arm64-call:identity:{kind}");
                return true;
            }
            case Runtime.RuntimeHelperKind.MonitorEnter or Runtime.RuntimeHelperKind.MonitorExit:
            {
                if (x0.Kind != ValueKind.Ref || x0 is MarkerExpr or NativeExpr
                    || x0.Type is not { IsValueType: false })
                    return Decline();
                Expr.EmitAs(ctx, x0, _f.Object);
                var monitor = new TypeReference(_module, _f.CorLibScope,
                    "System.Threading", "Monitor");
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(monitor,
                    kind == Runtime.RuntimeHelperKind.MonitorEnter ? "Enter" : "Exit",
                    MethodSignature.CreateStatic(_f.Void, [_f.Object])));
                Elided++;
                ClobberVolatiles();
                Counter($"arm64-call:identity:{kind}");
                return true;
            }
            case Runtime.RuntimeHelperKind.Box:
            {
                // Box(klass, &value): the value place proves the
                // boxed type exactly when it is a value-type place;
                // the descriptor argument must be descriptor-shaped
                // (marker or native klass load), never a managed
                // reference or constant that would make this some
                // other call wearing the anchored name.
                var value = GetRegRaw(1);
                // An unbound stack slot whose stored value is itself
                // a typed value-type expression proves the boxed
                // type just as a bound struct slot does: the store
                // that filled the slot is the value being boxed.
                // A descriptor marker naming a different type
                // declines here and keeps the existing descriptor
                // path, so the two proofs never disagree silently.
                Expr? slotValue = null;
                if (value is StackAddrPlaceholder unbound
                    && !TryFindStackStruct(unbound.Key, out _, out _)
                    && _slots.TryGetValue(unbound.Key, out var stored)
                    && stored is not (MarkerExpr or NativeExpr)
                    && stored.Type is { IsValueType: true } storedType
                    && storedType is not GenericParameterSignature
                    && storedType is not ByReferenceTypeSignature)
                {
                    var markerSig = x0 is MarkerExpr { Usage: { } usage }
                        ? _stubs.ToSig(_module, usage.Index) : null;
                    if (markerSig is null
                        || SignatureComparer.Default.Equals(markerSig, storedType))
                        slotValue = stored;
                }
                var valueType = slotValue?.Type ?? value switch
                {
                    AddressExpr { Target: { Type: { IsValueType: true } place } }
                        when place is not GenericParameterSignature => place,
                    StackAddrPlaceholder slot
                        when TryFindStackStruct(slot.Key, out var start, out var entry)
                        && start == slot.Key && entry.Type.IsValueType
                        && entry.Type is not GenericParameterSignature => entry.Type,
                    _ => null,
                };
                // Descriptor-proven box: the marker argument names
                // the boxed type exactly, so an unbound slot whose
                // tracked content is one compatible lane (the
                // underlying value of an enum, an untyped integer
                // result) or a lane-built struct whose every field
                // is tracked at its offset boxes as that type. The
                // content alone could not prove the type; the
                // descriptor alone could not prove the value;
                // together they prove the box. A reference, marker,
                // native or address lane, a width mismatch, a
                // neighbouring lane inside the value, or a struct
                // field with no tracked lane declines.
                Expr? markerBoxValue = null;
                if (valueType is null
                    && x0 is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } boxUsage }
                    && _stubs.ToSig(_module, boxUsage.Index) is { IsValueType: true } boxSig
                    && boxSig is not GenericParameterSignature and not ByReferenceTypeSignature
                    && value is StackAddrPlaceholder markerSlot
                    && !TryFindStackStruct(markerSlot.Key, out _, out _))
                {
                    var markerSize = Math.Max(1, _mem.ValueSize(boxSig));
                    if (Expr.KindOf(boxSig) == ValueKind.Struct
                        && _mem.TypeDefOf(boxSig) is >= 0 and var markerTd)
                    {
                        var fields = _mem.FieldsOf(markerTd, boxSig)
                            .Where(f => !f.IsStatic).ToList();
                        var covered = fields.Count > 0 && fields.All(f =>
                        {
                            var fieldType = _mem.FieldType(f, boxSig);
                            return _slots.TryGetValue(markerSlot.Key + f.Offset, out var lane)
                                && lane is not (MarkerExpr or NativeExpr or StackAddrPlaceholder)
                                && MarkerBoxLaneCompatible(Expr.KindOf(fieldType),
                                    Math.Max(1, _mem.ValueSize(fieldType)), lane.Kind,
                                    lane.Type is null ? null : Math.Max(1, _mem.ValueSize(lane.Type)),
                                    lane.Type is { IsValueType: false });
                        });
                        if (covered)
                        {
                            var bound = BindStackStruct(ctx, markerSlot.Key, boxSig);
                            markerBoxValue = new LocalExpr(bound);
                            valueType = boxSig;
                            Counter("arm64-box:marker-struct");
                        }
                    }
                    else if (Expr.KindOf(boxSig) is ValueKind.I4 or ValueKind.I8
                            or ValueKind.R4 or ValueKind.R8
                        && _slots.TryGetValue(markerSlot.Key, out var lane)
                        && lane is not (MarkerExpr or NativeExpr or StackAddrPlaceholder)
                        && MarkerBoxLaneCompatible(Expr.KindOf(boxSig), markerSize,
                            lane.Kind,
                            lane.Type is null ? null : Math.Max(1, _mem.ValueSize(lane.Type)),
                            lane.Type is { IsValueType: false })
                        && !_slots.Keys.Any(k => k > markerSlot.Key && k < markerSlot.Key + markerSize))
                    {
                        markerBoxValue = lane;
                        valueType = boxSig;
                        Counter($"arm64-box:marker-lane:{lane.GetType().Name}");
                    }
                }
                if (valueType is null || x0 is not (MarkerExpr or NativeExpr))
                {
                    // Producer-identity ranking: what the descriptor
                    // argument and the value slot actually hold when
                    // the box proof declines. Generic forms only.
                    Counter($"arm64-box-decline:x0={ExprForm(x0)}:x1={ExprForm(value)}"
                        + (value is StackAddrPlaceholder boxSlot
                            ? $":slot={StackAddrSlotForm(boxSlot.Key)}:layout={StackAddrSlotLayout(boxSlot.Key)}"
                            : ""));
                    return Decline();
                }
                if (markerBoxValue is not null)
                    Expr.EmitAs(ctx, markerBoxValue, valueType);
                else if (slotValue is not null)
                    Expr.EmitAs(ctx, slotValue, valueType);
                else if (value is AddressExpr address)
                    Expr.EmitAs(ctx, address.Target, valueType);
                else
                    Expr.EmitAs(ctx, LoadStackSlot(((StackAddrPlaceholder)value).Key,
                        Math.Max(1, _mem.ValueSize(valueType)), MethodShape.IsFloat(valueType)), valueType);
                ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(valueType));
                Result(_f.Object);
                return true;
            }
            case Runtime.RuntimeHelperKind.ObjectNew:
            {
                // Allocation identity is proven by the anchored name,
                // but only the pending shape is emitted here: a
                // descriptor marker keeps the existing allocation
                // paths, which carry constructor-argument evidence
                // this early dispatch would clobber. A
                // pending unmaterialised allocation in the first
                // argument register is that same allocation already
                // recognised from its descriptor (the descriptor was
                // transformed into the pending allocation by an
                // earlier descriptor call and preserved across it),
                // so this call is elided and the pending allocation
                // stands. A materialised object, a typed second
                // argument (a constructor argument wearing the
                // allocation name) or any other shape declines.
                if (GetRegRaw(1) is not NativeExpr) return Decline();
                if (x0 is NewObjExpr { IsMaterialized: false } pending
                    && !pending.Type.IsValueType
                    && pending.Type is not SzArrayTypeSignature and not ArrayTypeSignature)
                {
                    Elided++;
                    ClobberVolatiles();
                    _regs[0] = pending;
                    Counter("arm64-call:identity:ObjectNew:pending");
                    return true;
                }
                return Decline();
            }
            default:
                return false;
        }
    }

    // A tail wrapper around an anchored implementation: register
    // moves that preserve the first argument, then an unconditional
    // branch to a uniquely named implementation. The wrapper may
    // set up extra arguments, but every identity kind here reads
    // only the preserved first argument (box also reads the second,
    // so a move writing x1 declines for it by name check below).
    // Anything else — a move overwriting x0 from another register,
    // a memory operation, a conditional branch — declines.
    private string? WrapperAnchoredName(ulong targetVa, int depth = 0)
    {
        if (_symbolNames is null || depth > 3) return null;
        var code = _sym.Registration.Reader.Slice(targetVa, 24);
        var wroteSecond = false;
        for (var off = 0; off + 4 <= code.Length; off += 4)
        {
            var ins = Arm64Instruction.Decode(
                BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) return null;
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
                    or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP:
                    continue;
                case Arm64Mnemonic.MOV or Arm64Mnemonic.ORR
                    when ins.OperandCount >= 2
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Register:
                {
                    var dst = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
                    var src = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1));
                    // mov rd, rm encodes as orr rd, xzr, rm: the move
                    // source is the third operand and the second must
                    // be the zero register, else this is arithmetic.
                    if (ins.Mnemonic == Arm64Mnemonic.ORR)
                    {
                        if (src != 31 || ins.OperandCount < 3
                            || ins.GetOperand(2).Kind != Arm64OperandKind.Register)
                            return null;
                        src = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(2));
                    }
                    if (dst == 0 && src != 0) return null;
                    if (dst == 1) wroteSecond = true;
                    continue;
                }
                case Arm64Mnemonic.B when ins.OperandCount == 1:
                {
                    var impl = Arm64Lifter.BranchTarget(targetVa + (ulong)off, ins, 0);
                    if (impl == 0 || impl == targetVa) return null;
                    // A wrapper may tail into another wrapper; the
                    // identity is the anchored name at the end of
                    // the bounded chain, with every hop preserving
                    // the first argument.
                    var name = _symbolNames.GetValueOrDefault(impl)
                        ?? WrapperAnchoredName(impl, depth + 1);
                    if (name is null
                        || NamedIdentityKind(name, Runtime.RuntimeHelperKind.Unknown)
                            == Runtime.RuntimeHelperKind.Unknown
                        || wroteSecond && name == "il2cpp_value_box")
                        return null;
                    Counter($"arm64-call:identity-wrapper:{name}");
                    return name;
                }
                default:
                    return null;
            }
        }
        return null;
    }

    /// <summary>
    /// The string-allocation wrapper body shape: exactly
    /// <c>mov w1, #1; b impl</c>, where the implementation's bounded
    /// body calls the anchored string-with-length allocation. The
    /// wrapper alone proves nothing (many helpers set a boolean
    /// second argument), and a body that merely calls the anchored
    /// allocation proves nothing either; together with a proven
    /// literal first argument at the call site (checked by the
    /// identity emission, which declines otherwise) they name the
    /// literal-string allocation. Any other wrapper instruction, a
    /// second anchored-allocation call in the bounded body, or no
    /// anchored allocation to compare against declines.
    /// </summary>
    internal static ulong? StringWrapperImpl(ReadOnlySpan<byte> code, ulong va)
    {
        if (code.Length < 8) return null;
        // mov w1, #1
        if (BinaryPrimitives.ReadUInt32LittleEndian(code[..4]) != 0x52800021) return null;
        var branch = BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(4, 4));
        if ((branch & 0xFC000000) != 0x14000000) return null;
        var imm = (long)(branch & 0x03FFFFFF);
        if ((imm & 0x02000000) != 0) imm -= 0x04000000;
        var impl = (ulong)((long)(va + 4) + imm * 4);
        return impl == va ? null : impl;
    }

    private string? StringWrapperBodyName(ulong targetVa)
    {
        if (_symbolNames is null) return null;
        if (StringWrapperImpl(_sym.Registration.Reader.Slice(targetVa, 8), targetVa) is not { } impl)
            return null;
        var body = _sym.Registration.Reader.Slice(impl, 0x400);
        var anchoredCalls = 0;
        for (var off = 0; off + 4 <= body.Length; off += 4)
        {
            var ins = Arm64Instruction.Decode(
                BinaryPrimitives.ReadUInt32LittleEndian(body.Slice(off, 4)));
            if (ins.Mnemonic != Arm64Mnemonic.BL || ins.OperandCount != 1) continue;
            var callee = Arm64Lifter.BranchTarget(impl + (ulong)off, ins, 0);
            if (callee != 0
                && _symbolNames.GetValueOrDefault(callee) == "il2cpp_string_new_len")
                anchoredCalls++;
        }
        if (anchoredCalls != 1) return null;
        Counter("arm64-call:identity-string-wrapper-body");
        return "il2cpp_string_new_wrapper";
    }

    // The type a descriptor argument proves: a runtime-type marker
    // directly, or a TypeInfo marker's embedded descriptor
    // (byval_arg at four pointers into the class descriptor).
    private TypeSignature? DescriptorType(Expr expr) => expr switch
    {
        MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } usage }
            => _stubs.ToSig(_module, usage.Index),
        _ when ByvalArgInner(expr) is MarkerExpr
            { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } usage }
            => _stubs.ToSig(_module, usage.Index),
        _ => null,
    };

    private static Expr? ByvalArgInner(Expr expr) =>
        expr is BinaryExpr { Op.Code: CilCode.Add, Left: var inner, Right: ConstExpr { Value: 32 } }
            && inner is not (ConstExpr or NativeExpr)
            ? inner : null;

    // The unbox helper takes only the boxed object; the descriptor
    // register at the call site is a leftover argument, so the
    // type witness is the consumer. The one consumer that proves
    // the boxed type exactly is a load of the whole value at
    // offset zero whose result is this method's return value: the
    // load size and register class must match the return type's
    // size and kind, the loaded register must reach the return
    // register (directly or by one move) with only epilogue
    // instructions between it and the return, and nothing else may
    // read the unbox result first. A partial load, a load feeding
    // a call or an index, or a wider/narrower return declines:
    // naming a boxed type from those would invent it.
    internal static bool UnboxReturnLoadProven(
        ValueKind returnKind, int returnSize, int loadSize, bool floatLoad,
        bool dstIsReturn, bool movToReturn, bool retAfterEpilogue) =>
        retAfterEpilogue
        && (dstIsReturn || movToReturn)
        && loadSize == returnSize
        && returnSize is 1 or 2 or 4 or 8
        && (floatLoad
            ? returnKind is ValueKind.R4 or ValueKind.R8
            : returnKind is ValueKind.I4 or ValueKind.I8);

    private TypeSignature? UnboxReturnConsumerType()
    {
        var ret = _shape.ReturnType;
        if (ret is null || !ret.IsValueType || _curInsns is null) return null;
        var retKind = Expr.KindOf(ret);
        if (retKind is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
            return null;
        var retSize = _mem.ValueSize(ret);
        var returnReg = retKind is ValueKind.R4 or ValueKind.R8 ? 32 : 0;
        var end = Math.Min(_currentBlock?.End ?? _curInsns.Count, _curInsnIdx + 12);
        var defs = new List<int>();
        var reads = new List<int>();
        for (var i = _curInsnIdx + 1; i < end; i++)
        {
            var ins = _curInsns[i].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                or Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                return null;
            if (IsUnboxResultLoad(ins, out var dstKey, out var loadSize, out var floatLoad))
            {
                var dstIsReturn = dstKey == returnReg;
                var movToReturn = false;
                var j = i + 1;
                if (!dstIsReturn)
                {
                    // One move of the loaded register into the
                    // return register, before anything redefines
                    // either register or reads the unbox result.
                    for (; j < end; j++)
                    {
                        var next = _curInsns[j].Ins;
                        if (IsRegMove(next, returnReg, dstKey)) { movToReturn = true; j++; break; }
                        defs.Clear(); reads.Clear();
                        Arm64Lifter.ClassifyOperands(next, defs, reads);
                        if (defs.Contains(dstKey) || defs.Contains(returnReg) || reads.Contains(0)
                            || next.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                                or Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET)
                            return null;
                    }
                    if (!movToReturn) return null;
                }
                var retAfter = false;
                for (; j < Math.Min(_currentBlock?.End ?? _curInsns.Count, j + 8); j++)
                {
                    var next = _curInsns[j].Ins;
                    if (next.Mnemonic == Arm64Mnemonic.RET) { retAfter = true; break; }
                    if (!IsEpilogueInsn(next, returnReg)) return null;
                }
                return UnboxReturnLoadProven(retKind, retSize, loadSize, floatLoad,
                        dstIsReturn, movToReturn, retAfter)
                    ? ret
                    : null;
            }
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (reads.Contains(0) || defs.Contains(0)) return null;
        }
        return null;
    }

    // The following managed call can also name the boxed type:
    // the unbox result address passed as the receiver of a
    // value-type instance method or as a by-reference value-type
    // parameter, or a whole-value load at offset zero passed as a
    // value-type parameter of exactly the load size and kind.
    // Every candidate at the call target must agree on the type;
    // a generic declaring type (whose instantiation the address
    // alone cannot name), an ambiguous candidate set, any other
    // read or redefinition of the address or loaded value, and a
    // branch or call in between decline.
    internal static bool UnboxCallLoadProven(
        ValueKind paramKind, int paramSize, int loadSize, bool floatLoad) =>
        loadSize == paramSize
        && paramSize is 1 or 2 or 4 or 8
        && (floatLoad
            ? paramKind is ValueKind.R4 or ValueKind.R8
            : paramKind is ValueKind.I4 or ValueKind.I8);

    private TypeSignature? UnboxCallConsumerType(out string? form)
    {
        form = null;
        if (_curInsns is null) return null;
        var end = Math.Min(_currentBlock?.End ?? _curInsns.Count, _curInsnIdx + 16);
        var addressReg = 0;
        var loadDst = -1;
        var loadSize = 0;
        var floatLoad = false;
        var defs = new List<int>();
        var reads = new List<int>();
        for (var i = _curInsnIdx + 1; i < end; i++)
        {
            var item = _curInsns[i];
            var ins = item.Ins;
            if (ins.Mnemonic == Arm64Mnemonic.BL)
                return ManagedUnboxArgType(
                    Arm64Lifter.BranchTarget(item.Address, ins, 0),
                    addressReg, loadDst, loadSize, floatLoad, out form);
            if (ins.Mnemonic is Arm64Mnemonic.BLR or Arm64Mnemonic.B
                or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                return null;
            if (addressReg == 0 && loadDst < 0
                && IsUnboxResultLoad(ins, out var dstKey, out var size, out var isFloat))
            {
                loadDst = dstKey;
                loadSize = size;
                floatLoad = isFloat;
                if (dstKey == 0) addressReg = -1;
                continue;
            }
            if (TryRegMove(ins, out var moveDst, out var moveSrc))
            {
                if (moveSrc == addressReg && addressReg >= 0) addressReg = moveDst;
                else if (moveSrc == loadDst && loadDst >= 0) loadDst = moveDst;
                else if (moveDst == addressReg || moveDst == loadDst) return null;
                continue;
            }
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (addressReg >= 0 && (reads.Contains(addressReg) || defs.Contains(addressReg)))
                return null;
            if (loadDst >= 0 && defs.Contains(loadDst)) return null;
        }
        return null;
    }

    private TypeSignature? ManagedUnboxArgType(ulong targetVa, int addressReg,
        int loadDst, int loadSize, bool floatLoad, out string? form)
    {
        form = null;
        var candidates = _sym.Map.CandidatesAt(targetVa);
        if (candidates.Count == 0 || candidates.Count > 8) return null;
        TypeSignature? agreed = null;
        string? agreedForm = null;
        foreach (var candidate in candidates)
        {
            if ((uint)candidate.MethodIndex >= (uint)_sym.Metadata.Methods.Length)
                return null;
            var shape = MethodShape.Create(_sym.Metadata, _sym.Registration,
                _stubs, _mem, _module, candidate.MethodIndex,
                candidate.MethodSpecIndex, forCallSite: true);
            var layout = Arm64NamedCall.Layout(!shape.IsStatic,
                shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            TypeSignature? sig = null;
            string? sigForm = null;
            var conflict = false;
            void Offer(TypeSignature? offered, string offeredForm)
            {
                if (offered is null || conflict) return;
                if (sig is not null
                    && !SignatureComparer.Default.Equals(sig, offered))
                    conflict = true;
                else { sig = offered; sigForm = offeredForm; }
            }
            if (!shape.IsStatic && shape.DeclaringIsValueType && addressReg == 0)
            {
                var declTd = _sym.Metadata.Methods[candidate.MethodIndex].DeclaringType;
                if ((_stubs.GetTypeDef(declTd)?.GenericParameters.Count ?? 1) == 0)
                    Offer(_stubs.TypeRefFor(_module, declTd)?.ToTypeSignature(true),
                        "call-receiver");
            }
            for (var i = 0; i < shape.Parameters.Count; i++)
            {
                var alloc = layout[(shape.IsStatic ? 0 : 1) + i];
                var param = shape.Parameters[i];
                if (addressReg >= 0
                    && alloc.Place == Arm64NamedCall.ArgPlace.XReg
                    && alloc.Index == addressReg
                    && param is ByReferenceTypeSignature { BaseType: { IsValueType: true } byRefBase })
                    Offer(byRefBase, "call-byref");
                var loadAlloc = loadDst >= 32
                    ? alloc.Place == Arm64NamedCall.ArgPlace.VReg && alloc.Index == loadDst - 32
                    : loadDst >= 0 && alloc.Place == Arm64NamedCall.ArgPlace.XReg
                        && alloc.Index == loadDst;
                if (loadAlloc && param.IsValueType
                    && UnboxCallLoadProven(Expr.KindOf(param), _mem.ValueSize(param),
                        loadSize, floatLoad))
                    Offer(param, "call-loadarg");
            }
            if (sig is null || conflict) return null;
            if (agreed is not null
                && !SignatureComparer.Default.Equals(agreed, sig))
                return null;
            agreed = sig;
            agreedForm = sigForm;
        }
        form = agreedForm;
        return agreed;
    }

    private static bool TryRegMove(in Arm64Instruction ins, out int dstKey, out int srcKey)
    {
        dstKey = -1;
        srcKey = -1;
        if (ins.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.ORR)
            || ins.OperandCount < 2
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register)
            return false;
        dstKey = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
        if (ins.Mnemonic == Arm64Mnemonic.MOV)
        {
            if (ins.GetOperand(1).Kind != Arm64OperandKind.Register) return false;
            srcKey = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1));
            return dstKey >= 0 && srcKey >= 0;
        }
        if (ins.OperandCount < 3
            || ins.GetOperand(1).Kind != Arm64OperandKind.Register
            || !((Arm64RegisterOperand)ins.GetOperand(1)).IsZeroRegister
            || ins.GetOperand(2).Kind != Arm64OperandKind.Register)
            return false;
        srcKey = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(2));
        return dstKey >= 0 && srcKey >= 0;
    }

    private static bool IsUnboxResultLoad(in Arm64Instruction ins,
        out int dstKey, out int loadSize, out bool floatLoad)
    {
        dstKey = -1;
        loadSize = 0;
        floatLoad = false;
        if (ins.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW
                or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
                or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH or Arm64Mnemonic.LDURSW)
            || ins.OperandCount != 2
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register
            || ins.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var acc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
        if (Arm64Lifter.RawRegKey(acc.BaseRegister) != 0 || acc.Immediate != 0
            || acc.HasIndexRegister || acc.IsPreIncrement)
            return false;
        var dst = (Arm64RegisterOperand)ins.GetOperand(0);
        dstKey = Arm64Lifter.RegKey(dst);
        floatLoad = dst.Value.Kind >= Arm64RegisterKind.VScalar;
        if (floatLoad && dst.Value.VKind is not (Arm64RegisterVKind.S or Arm64RegisterVKind.D))
            return false;
        loadSize = LoadStoreSize(ins.Mnemonic, dst);
        return dstKey >= 0;
    }

    private static bool IsRegMove(in Arm64Instruction ins, int dstKey, int srcKey)
    {
        if (ins.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.ORR)
            || ins.OperandCount < 2
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register
            || Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) != dstKey)
            return false;
        if (ins.Mnemonic == Arm64Mnemonic.MOV)
            return ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == srcKey;
        // mov rd, rm encodes as orr rd, xzr, rm.
        return ins.OperandCount >= 3
            && ins.GetOperand(1).Kind == Arm64OperandKind.Register
            && ((Arm64RegisterOperand)ins.GetOperand(1)).IsZeroRegister
            && ins.GetOperand(2).Kind == Arm64OperandKind.Register
            && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(2)) == srcKey;
    }

    private static bool HasStackMemoryOperand(in Arm64Instruction ins)
    {
        for (var oi = 0; oi < ins.OperandCount; oi++)
            if (ins.GetOperand(oi).Kind == Arm64OperandKind.Memory
                && ((Arm64MemoryOperand)ins.GetOperand(oi)).Accessor
                    .BaseRegister.Kind == Arm64RegisterKind.SP)
                return true;
        return false;
    }

    private static bool IsEpilogueInsn(in Arm64Instruction ins, int returnReg)
    {
        if (ins.Mnemonic is Arm64Mnemonic.NOP or Arm64Mnemonic.HINT or Arm64Mnemonic.BTI)
            return true;
        var defs = new List<int>();
        var reads = new List<int>();
        Arm64Lifter.ClassifyOperands(ins, defs, reads);
        if (defs.Contains(returnReg)) return false;
        return ins.Mnemonic switch
        {
            // Callee-save restores and stack teardown.
            Arm64Mnemonic.LDP or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR =>
                HasStackMemoryOperand(ins),
            Arm64Mnemonic.ADD or Arm64Mnemonic.SUB =>
                ins.OperandCount >= 2
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.Kind == Arm64RegisterKind.SP,
            Arm64Mnemonic.MOV or Arm64Mnemonic.ORR => true,
            _ => false,
        };
    }

    // Generic form of the first consumer of an unbox result, for
    // ranking the decline pool: a load at a displacement and size,
    // a call, a return, or another first read.
    private string UnboxConsumerForm()
    {
        if (_curInsns is null) return "none";
        var end = Math.Min(_currentBlock?.End ?? _curInsns.Count, _curInsnIdx + 9);
        var defs = new List<int>();
        var reads = new List<int>();
        for (var i = _curInsnIdx + 1; i < end; i++)
        {
            var ins = _curInsns[i].Ins;
            if (IsUnboxResultLoad(ins, out var dstKey, out var loadSize, out var floatLoad))
                return $"load-dst{(dstKey == 0 ? "x0" : dstKey == 32 ? "v0" : "other")}"
                    + $"-size{loadSize}{(floatLoad ? "-float" : "")}";
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) return "call";
            if (ins.Mnemonic == Arm64Mnemonic.RET) return "ret";
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (reads.Contains(0))
                return $"read-{ins.Mnemonic.ToString().ToLowerInvariant()}";
            if (defs.Contains(0)) return "redefined";
        }
        return "none";
    }

    // An elided call that does not model its x0 result: if a later
    // instruction reads x0, that read is unknown-register residue,
    // so rank these paths by argument forms and what follows.
    private void CounterElideDrop(string path) =>
        Counter($"arm64-elide-drop:{path}:x0={ExprForm(GetRegRaw(0))}"
            + $":x1={(_regs.TryGetValue(1, out var x1) ? ExprForm(x1) : "absent")}"
            + $":next={NextInsnForms(4)}"
            + $":static={(_shape.IsStatic ? "yes" : "no")}"
            + $":params{Math.Min(_shape.Parameters.Count, 9)}"
            + $":retkind={Expr.KindOf(_shape.ReturnType)}");

    private string NextInsnForms(int count)
    {
        if (_curInsns is not { } insns) return "none";
        var forms = new List<string>();
        for (var i = _curInsnIdx + 1; i < insns.Count && forms.Count < count; i++)
            forms.Add(insns[i].Ins.Mnemonic.ToString().ToLowerInvariant());
        return forms.Count == 0 ? "end" : string.Join("+", forms);
    }

    private bool TryEmitNamedHelper(EmitContext ctx, string name)
    {
        if (IsStructCopyName(name))
            return TryEmitCopyHelper(ctx, name);
        if (name.Contains("wbarrier", StringComparison.OrdinalIgnoreCase)
            || name.Contains("runtime_class_init", StringComparison.OrdinalIgnoreCase)
            || name.Contains("metadata_init", StringComparison.OrdinalIgnoreCase))
        {
            Elided++;
            var a0 = GetRegRaw(0);
            ClobberVolatiles();
            if (a0 is MarkerExpr or StringExpr) _regs[0] = a0;
            Counter("arm64-call:direct:plt-helper-elided");
            return true;
        }
        if (name == "il2cpp_object_new"
            && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } ou } ouExpr
            && _stubs.ToSig(_module, ou.Index) is { } ot)
        {
            Elided++;
            ClobberVolatiles();
            var td = ouExpr.Index >= 0 ? _stubs.GetTypeDef(ouExpr.Index)
                : (_mem.TypeDefOf(ot) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
            _regs[0] = new NewObjExpr(ot, td, new RegisterTracker(_body, _f));
            Counter($"arm64-call:direct:plt-object-new:sig={TypeFormForCounter(ot)}:x1={ExprForm(GetRegRaw(1))}");
            return true;
        }
        if (name is "abort" or "__stack_chk_fail"
            || name.Contains("raise_exception", StringComparison.Ordinal)
            || name.Contains("il2cpp_codegen_raise_", StringComparison.Ordinal))
        {
            Elided++;
            var ex = GetRegRaw(0);
            if (ex.Kind == ValueKind.Ref && IsExceptionType(ex.Type)) ex.Emit(ctx);
            else ctx.IL.Add(CilOpCodes.Ldnull);
            ClobberVolatiles();
            ctx.IL.Add(CilOpCodes.Throw);
            Counter("arm64-call:direct:plt-noreturn");
            return true;
        }
        return false;
    }

    /// <summary>Managed pointer to a boxed value: <c>unbox</c>, not a copy.</summary>
    private sealed class UnboxAddressExpr(Expr value, TypeSignature targetType) : Expr
    {
        internal override IReadOnlyList<Expr> Children => [value];
        public override TypeSignature Type => targetType.MakeByReferenceType();
        public override ValueKind Kind => ValueKind.Native;
        internal override string DescribeAddress() => $"unbox({value.DescribeAddress()}, {targetType.Name})";
        public override void Emit(EmitContext ctx)
        {
            Expr.EmitAs(ctx, value, ctx.Module.CorLibTypeFactory.Object);
            ctx.IL.Add(CilOpCodes.Unbox, TypeToken(targetType));
        }
    }
}
