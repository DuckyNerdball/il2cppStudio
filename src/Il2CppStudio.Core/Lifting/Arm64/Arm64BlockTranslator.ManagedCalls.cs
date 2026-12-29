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
    private bool EmitManagedCall(EmitContext ctx, int methodIndex, int specIndex, Expr? explicitThis,
        IReadOnlyList<TypeSignature>? classArgsOverride = null)
    {
        if (methodIndex < 0 && specIndex >= 0 && specIndex < _sym.Registration.MethodSpecs.Count)
            methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
        if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;

        var baseShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex, forCallSite: true, classArgsOverride: classArgsOverride);
        // Exact instantiation proof: the hidden method-info argument, at
        // its AAPCS64 layout position (register or stack slot), carries
        // the MethodRef usage for this method definition.
        var baseLayout = Arm64NamedCall.Layout(!baseShape.IsStatic,
            baseShape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        var miAlloc = baseLayout[^1];
        var miValue = miAlloc.Place switch
        {
            Arm64NamedCall.ArgPlace.XReg => GetRegRaw(miAlloc.Index),
            Arm64NamedCall.ArgPlace.Stack => LoadStackSlot(miAlloc.Index - _spDelta, 8, false),
            _ => null,
        };
        if (miValue is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
            && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count && _sym.Registration.MethodSpecs[mu.Index].MethodDefinitionIndex == methodIndex)
            specIndex = mu.Index;

        var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
        if (target is null) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex, forCallSite: true, classArgsOverride: classArgsOverride);

        Expr? thisVal = null;
        if (!shape.IsStatic)
        {
            var regThis = GetRegRaw(0);
            thisVal = explicitThis ?? regThis;
            if (!shape.DeclaringIsValueType && explicitThis is null && !_shape.IsStatic && thisVal is not ConstExpr { Value: 0 })
            {
                var curDeclTd = _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType;
                var calleeDeclTd = _sym.Metadata.Methods[methodIndex].DeclaringType;
                if (calleeDeclTd == curDeclTd || _mem.IsStrictDerivedFrom(curDeclTd, calleeDeclTd))
                {
                    var incompatible = thisVal is NativeExpr || thisVal.Kind != ValueKind.Ref
                        || (thisVal.Type is not null && _mem.TypeDefOf(thisVal.Type) is >= 0 and var actTd
                            && actTd != calleeDeclTd && !_mem.IsStrictDerivedFrom(actTd, calleeDeclTd) && !_mem.IsStrictDerivedFrom(calleeDeclTd, actTd));
                    if (incompatible)
                        thisVal = new ArgExpr(_method.Parameters.ThisParameter!, _method.DeclaringType!.ToTypeSignature(false));
                }
            }
        }
        CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisVal, _sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
        if (thisVal is NewObjExpr { IsMaterialized: false } inlined && _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor"
            && DelegateCtorFor(inlined, target) is null
            && inlined.Definition is not null && _stubs.GetMethodDef(methodIndex)?.DeclaringType != inlined.Definition)
        {
            // Derived constructor inlined: materialize the uninitialized allocation, then run the
            // base constructor with its real arguments instead of dropping the call.
            var inlinedLocal = inlined.Materialize(ctx);
            inlinedLocal.Emit(ctx);
            var inlinedLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], inlinedLayout[(shape.IsStatic ? 0 : 1) + i]);
            ctx.IL.Add(CilOpCodes.Call, target);
            ClobberVolatiles();
            foreach (var k in _regs.Where(e => ReferenceEquals(e.Value, inlined)).Select(e => e.Key).ToList()) _regs[k] = inlinedLocal;
            return true;
        }
        if (thisVal is NewObjExpr { IsMaterialized: false } pending && _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor")
        {
            var pendingLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], pendingLayout[(shape.IsStatic ? 0 : 1) + i]);
            ctx.IL.Add(CilOpCodes.Newobj, DelegateCtorFor(pending, target) ?? target);
            ClobberVolatiles();
            var obj = NewLocal(pending.Type);
            ctx.IL.Add(CilOpCodes.Stloc, obj);
            var localExpr = new LocalExpr(obj);
            foreach (var k in _regs.Where(e => ReferenceEquals(e.Value, pending)).Select(e => e.Key).ToList()) _regs[k] = localExpr;
            return true;
        }

        if (thisVal is not null)
        {
            var baseTarget = target is MethodSpecification ms ? ms.Method : target;
            var declSig = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                ? ts
                : _stubs.TypeRefFor(_module, _sym.Metadata.Methods[methodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType);
            if (shape.DeclaringIsValueType)
            {
                var rawTarget = thisVal is AddressExpr ae ? ae.Target : thisVal;
                var rawType = rawTarget.Type is ByReferenceTypeSignature br ? br.BaseType : rawTarget.Type;
                if (thisVal is StackAddrPlaceholder thisSp && declSig is not null)
                {
                    var spLoc = BindStackStruct(ctx, thisSp.Key, declSig);
                    ctx.IL.Add(CilOpCodes.Ldloca, spLoc);
                }
                else if (declSig is not null && rawType is not null && !SignatureComparer.Default.Equals(rawType, declSig))
                {
                    if (_mem.TypeDefOf(rawType) is >= 0 and var srcTd && _mem.StructField(rawTarget, srcTd, 0) is { } f0
                        && f0.Type is not null && SignatureComparer.Default.Equals(f0.Type, declSig))
                    {
                        new AddressExpr(f0).Emit(ctx);
                    }
                    else if (thisVal is not MarkerExpr)
                    {
                        Expr.EmitAs(ctx, rawTarget, declSig);
                        var tmp = NewLocal(declSig);
                        ctx.IL.Add(CilOpCodes.Stloc, tmp);
                        ctx.IL.Add(CilOpCodes.Ldloca, tmp);
                    }
                    else thisVal.Emit(ctx);
                }
                else if (thisVal is AddressExpr || thisVal.Type is ByReferenceTypeSignature) thisVal.Emit(ctx);
                else if (thisVal is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr) new AddressExpr(thisVal).Emit(ctx);
                else if (declSig is not null && thisVal is not MarkerExpr)
                {
                    Expr.EmitAs(ctx, thisVal, declSig);
                    var tmp = NewLocal(declSig);
                    ctx.IL.Add(CilOpCodes.Stloc, tmp);
                    ctx.IL.Add(CilOpCodes.Ldloca, tmp);
                }
                else new AddressExpr(thisVal).Emit(ctx);
            }
            else if (declSig is not null && declSig.FullName is "System.Enum" or "System.Object" or "System.ValueType"
                && thisVal is StackAddrPlaceholder boxSp
                && _slots.TryGetValue(boxSp.Key, out var kSlot)
                && kSlot is MarkerExpr { Marker: MarkerKind.Klass or MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } eu }
                && _slots.TryGetValue(boxSp.Key + 16, out var enumVal)
                && _stubs.ToSig(_module, eu.Index) is { IsValueType: true } enumSig)
            {
                Expr.EmitAs(ctx, enumVal, enumSig);
                ctx.IL.Add(CilOpCodes.Box, enumSig.ToTypeDefOrRef());
            }
            else if (thisVal is ConstExpr { Value: 0 }) ctx.IL.Add(CilOpCodes.Ldnull);
            else if (declSig is not null)
            {
                Expr.EmitAs(ctx, thisVal, declSig);
                if (thisVal.Kind == ValueKind.Ref && Expr.KindOf(declSig) == ValueKind.Ref && thisVal.Type is not null)
                {
                    var declTd = _mem.TypeDefOf(declSig);
                    var actualTd = _mem.TypeDefOf(thisVal.Type);
                    if (declTd >= 0 && actualTd >= 0 && declTd != actualTd && !_mem.IsStrictDerivedFrom(actualTd, declTd)
                        && (_mem.IsStrictDerivedFrom(declTd, actualTd)
                            || ((uint)declTd < (uint)_sym.Metadata.TypeDefinitions.Length && !_sym.Metadata.TypeDefinitions[declTd].IsInterface)))
                        ctx.IL.Add(CilOpCodes.Castclass, declSig.ToTypeDefOrRef());
                }
            }
            else thisVal.Emit(ctx);
        }
        var x8BeforeCall = _regs.GetValueOrDefault(8);
        var callLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], callLayout[(shape.IsStatic ? 0 : 1) + i]);

        var curTd = (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length
            ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1;
        var declTdCall = _sym.Metadata.Methods[methodIndex].DeclaringType;
        var isBaseCall = explicitThis is null
            && thisVal is ArgExpr { Parameter.Index: -1 }
            && !shape.IsStatic && !shape.DeclaringIsValueType
            && curTd >= 0 && declTdCall != curTd
            && (_sym.Metadata.Methods[methodIndex].Flags & 0x0040) != 0
            && _mem.IsStrictDerivedFrom(curTd, declTdCall);
        ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType && !isBaseCall ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
        ClobberVolatiles();

        var rk = Expr.KindOf(shape.ReturnType);
        if (rk == ValueKind.Void) return true;
        var res = NewLocal(shape.ReturnType);
        ctx.IL.Add(CilOpCodes.Stloc, res);
        var resExpr = new LocalExpr(res);
        if (IsHfa(shape.ReturnType, out var rCount, out _))
        {
            var td = _mem.TypeDefOf(shape.ReturnType);
            for (var c = 0; c < rCount; c++)
                _regs[32 + c] = (td >= 0 ? _mem.StructField(resExpr, td, c * 4) : null) ?? new StructChunkExpr(resExpr, c * 4, 4);
            return true;
        }
        if (rk == ValueKind.Struct && !IsHfa(shape.ReturnType, out _, out _))
        {
            var vsize = _mem.ValueSize(shape.ReturnType);
            if (shape.HasReturnBuffer || vsize > 16)
            {
                var trackedSize = Math.Max(vsize, 16);
                if (x8BeforeCall is StackAddrPlaceholder retSp)
                {
                    ClearSlotRange(retSp.Key, trackedSize);
                    _stackStructs[retSp.Key] = (res, shape.ReturnType, trackedSize);
                }
                _regs[0] = new AddressExpr(resExpr);
                return true;
            }
            if (vsize is > 8 and <= 16 && _mem.TypeDefOf(shape.ReturnType) is >= 0 and var sTd)
            {
                _regs[0] = _mem.StructField(resExpr, sTd, 0) ?? resExpr;
                if (_mem.StructField(resExpr, sTd, 8) is { } f8) _regs[1] = f8;
                return true;
            }
        }
        _regs[MethodShape.IsFloat(shape.ReturnType) ? 32 : 0] = resExpr;
        return true;
    }

    /// <summary>
    /// Generic invoker dispatch: the call target is the invoker word
    /// (+0x10) of a method descriptor whose MethodRef usage names
    /// the instantiation, x0 carries that descriptor's method
    /// pointer, x1 the descriptor itself, x2 the receiver and x3
    /// the argument array. Every leg must agree on the same usage
    /// and every array slot must prove its parameter value (a stored
    /// value of the parameter kind, the address of a place of the
    /// parameter type, a by-reference local of it, or a tracked
    /// stack slot holding it); an integer local holding an unproven
    /// address, a missing slot, or a by-reference parameter declines
    /// to the visible native-call residue. The invoker returns the
    /// object itself for a reference result and a pointer to the
    /// result storage otherwise, so a value result is modelled as
    /// the address of its local.
    /// </summary>
    private bool TryEmitInvokerCall(EmitContext ctx, Expr targetExpr)
    {
        if (!_invokerCandidates.TryGetValue(targetExpr, out var marker)
            || marker.Usage is not { Kind: MetadataUsageKind.MethodRef } usage
            || (uint)usage.Index >= (uint)_sym.Registration.MethodSpecs.Count)
            return false;
        var spec = _sym.Registration.MethodSpecs[usage.Index];
        bool SameUsage(Expr e, MarkerKind kind) =>
            e is MarkerExpr m && m.Marker == kind
            && m.Usage is { Kind: MetadataUsageKind.MethodRef } u && u.Index == usage.Index;
        if (!SameUsage(GetRegRaw(0), MarkerKind.MethodPointer)
            || !SameUsage(GetRegRaw(1), MarkerKind.MethodInfo)
            || GetRegRaw(3) is not StackAddrPlaceholder argsArray)
        {
            Counter("arm64-invoker-call:decline:legs");
            return false;
        }
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            spec.MethodDefinitionIndex, usage.Index, forCallSite: true);
        var target = _stubs.MethodRefFor(_module, spec.MethodDefinitionIndex, usage.Index);
        if (target is null) return false;
        Expr? receiver = null;
        if (!shape.IsStatic)
        {
            receiver = GetRegRaw(2);
            if (receiver.Kind != ValueKind.Ref || receiver.Type is null
                || receiver is MarkerExpr or NativeExpr or ConstExpr)
            {
                Counter("arm64-invoker-call:decline:receiver");
                return false;
            }
        }
        var paramValues = new List<Expr>();
        for (var i = 0; i < shape.Parameters.Count; i++)
        {
            var pt = shape.Parameters[i];
            if (pt is ByReferenceTypeSignature
                || !_slots.TryGetValue(argsArray.Key + i * 8, out var slot))
            {
                Counter("arm64-invoker-call:decline:slot");
                return false;
            }
            Expr? value = slot switch
            {
                AddressExpr addr when addr.Target.Type is { } at
                    && SignatureComparer.Default.Equals(at, pt) => addr.Target,
                LocalExpr local when local.Local.VariableType is ByReferenceTypeSignature br
                    && SignatureComparer.Default.Equals(br.BaseType, pt) => new IndirectExpr(local, pt),
                StackAddrPlaceholder sp when _mem.ValueSize(pt) is > 0 and <= 8
                    => LoadStackSlot(sp.Key, Math.Max(1, _mem.ValueSize(pt)), MethodShape.IsFloat(pt)),
                _ when slot.Kind == Expr.KindOf(pt) && slot is not (NativeExpr or MarkerExpr) => slot,
                _ => null,
            };
            if (value is null || value is NativeExpr or MarkerExpr
                || value.Kind != Expr.KindOf(pt))
            {
                Counter($"arm64-invoker-call:decline:param:{ExprForm(slot)}"
                    + $":param={Expr.KindOf(pt)}/{_mem.SpecialTypeCategory(pt)}"
                    + (slot is LocalExpr slotLocal
                        && _joinLocalSources.TryGetValue(slotLocal.Local, out var slotSources)
                        ? $":sources={string.Join("+", slotSources.Order())}"
                        : ":sources=none"));
                return false;
            }
            paramValues.Add(value);
        }
        if (receiver is not null)
        {
            var declSig = _stubs.TypeRefFor(_module,
                    _sym.Metadata.Methods[spec.MethodDefinitionIndex].DeclaringType)
                ?.ToTypeSignature(shape.DeclaringIsValueType);
            if (declSig is null) return false;
            Expr.EmitAs(ctx, receiver, declSig);
            var declTd = _mem.TypeDefOf(declSig);
            var actualTd = _mem.TypeDefOf(receiver.Type);
            if (declTd >= 0 && actualTd >= 0 && declTd != actualTd
                && !_mem.IsStrictDerivedFrom(actualTd, declTd))
                ctx.IL.Add(CilOpCodes.Castclass, declSig.ToTypeDefOrRef());
        }
        for (var i = 0; i < paramValues.Count; i++)
            Expr.EmitAs(ctx, paramValues[i], shape.Parameters[i]);
        ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType
            ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
        ClobberVolatiles();
        if (Expr.KindOf(shape.ReturnType) != ValueKind.Void)
        {
            var res = NewLocal(shape.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            _regs[0] = Expr.KindOf(shape.ReturnType) == ValueKind.Ref
                ? new LocalExpr(res)
                : new AddressExpr(new LocalExpr(res));
        }
        Counter($"arm64-invoker-call:emitted:params{shape.Parameters.Count}"
            + $":ret={Expr.KindOf(shape.ReturnType)}");
        return true;
    }

    /// <summary>
    /// Direct generic-context dispatch: the call target is the
    /// method-pointer word of a method descriptor whose usage names
    /// the instantiation, and the hidden method-info argument at
    /// its layout position carries that same descriptor. Both legs
    /// naming one usage prove the callee identity; a descriptor at
    /// any other position, a receiver that is a marker or native
    /// residue, or a parameter register holding a marker declines
    /// to the visible native-call residue. The managed emission
    /// models the return register (including the float register)
    /// from the proven signature.
    /// </summary>
    internal static bool MethodPointerAgrees(Expr pointer, Expr? methodInfo) =>
        pointer is MarkerExpr { Marker: MarkerKind.MethodPointer, Usage: { } pointerUsage }
        && methodInfo is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } miUsage }
        && miUsage.Kind == pointerUsage.Kind && miUsage.Index == pointerUsage.Index;

    // A marker in a parameter register is proven only when the
    // parameter type itself names the marker's managed form: a
    // native-width parameter taking a method descriptor is a
    // function pointer (ldftn), a runtime type handle taking a
    // type descriptor is a type token, and a runtime field handle
    // taking a field descriptor is a field token. EmitCallParam
    // emits exactly those forms; every other marker/parameter
    // pairing would need a reinterpretation to express, so it
    // declines to the visible native-call residue.
    private bool MarkerParamProven(MarkerExpr marker, TypeSignature parameter) =>
        MarkerParamFormProven(marker.Marker, Expr.KindOf(parameter), parameter.FullName,
            marker switch
            {
                { Marker: MarkerKind.MethodInfo, Usage: { } methodUsage } =>
                    FunctionPointer(methodUsage) is not null,
                { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } typeUsage } =>
                    _stubs.ToSig(_module, typeUsage.Index) is not null,
                { Marker: MarkerKind.FieldInfo, Usage: { Kind: MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva } fieldUsage } =>
                    _mem.ResolveFieldRefDescriptor(fieldUsage.Index) is not null,
                _ => false,
            });

    // The marker/parameter pairing classification above, as a pure
    // predicate over the proven forms so synthetic fixtures can pin
    // the decline side without a binary.
    internal static bool MarkerParamFormProven(
        MarkerKind marker, ValueKind parameterKind, string? parameterFullName,
        bool descriptorResolves) =>
        descriptorResolves
        && ((parameterKind == ValueKind.Native && marker == MarkerKind.MethodInfo)
            || (parameterFullName == "System.RuntimeTypeHandle" && marker == MarkerKind.Il2CppType)
            || (parameterFullName == "System.RuntimeFieldHandle" && marker == MarkerKind.FieldInfo));

    private bool TryEmitMethodPointerCall(EmitContext ctx, Expr targetExpr)
    {
        if (targetExpr is not MarkerExpr { Marker: MarkerKind.MethodPointer } pointer)
            return false;
        int methodIndex, specIndex;
        if (pointer.Usage is { Kind: MetadataUsageKind.MethodRef } usage
            && (uint)usage.Index < (uint)_sym.Registration.MethodSpecs.Count)
        {
            specIndex = usage.Index;
            methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
        }
        else if (pointer.Usage is { Kind: MetadataUsageKind.MethodDef } defUsage
            && (uint)defUsage.Index < (uint)_sym.Metadata.Methods.Length)
        {
            specIndex = -1;
            methodIndex = defUsage.Index;
        }
        else
        {
            Counter($"arm64-methodpointer-call:decline:usage={(pointer.Usage?.Kind.ToString() ?? "none")}");
            return false;
        }
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            methodIndex, specIndex, forCallSite: true);
        var layout = Arm64NamedCall.Layout(!shape.IsStatic,
            shape.Parameters.Select(pt => ArgShapeOf(pt)).ToList());
        var miAlloc = layout[^1];
        var miValue = miAlloc.Place switch
        {
            Arm64NamedCall.ArgPlace.XReg => _regs.GetValueOrDefault(miAlloc.Index),
            Arm64NamedCall.ArgPlace.Stack => _slots.GetValueOrDefault(miAlloc.Index - _spDelta),
            _ => null,
        };
        var miAgrees = MethodPointerAgrees(pointer, miValue);
        if (!miAgrees)
        {
            Counter($"arm64-methodpointer-call:decline:methodinfo:alloc={miAlloc.Place}{miAlloc.Index}"
                + $":value={(miValue is null ? "absent" : ExprForm(miValue))}"
                + $":static={(shape.IsStatic ? "yes" : "no")}:params{Math.Min(shape.Parameters.Count, 9)}"
                + $":ret={Expr.KindOf(shape.ReturnType)}");
            return false;
        }
        if (!shape.IsStatic)
        {
            var receiver = GetRegRaw(0);
            var receiverOk = shape.DeclaringIsValueType
                ? receiver is AddressExpr or LocalExpr or ArgExpr or FieldExpr
                    or StaticFieldExpr or ArrayElementExpr or StackAddrPlaceholder
                : receiver.Kind == ValueKind.Ref && receiver.Type is not null
                    && receiver is not (MarkerExpr or NativeExpr or ConstExpr);
            if (!receiverOk)
            {
                Counter($"arm64-methodpointer-call:decline:receiver:{ExprForm(receiver)}"
                    + $":valuedecl={(shape.DeclaringIsValueType ? "yes" : "no")}");
                return false;
            }
        }
        for (var i = 0; i < shape.Parameters.Count; i++)
        {
            var alloc = layout[(shape.IsStatic ? 0 : 1) + i];
            var value = alloc.Place switch
            {
                Arm64NamedCall.ArgPlace.XReg => _regs.GetValueOrDefault(alloc.Index),
                Arm64NamedCall.ArgPlace.VReg => _regs.GetValueOrDefault(32 + alloc.Index),
                Arm64NamedCall.ArgPlace.Stack => _slots.GetValueOrDefault(alloc.Index - _spDelta),
                _ => null,
            };
            if (value is MarkerExpr markerValue
                && !MarkerParamProven(markerValue, shape.Parameters[i]))
            {
                Counter($"arm64-methodpointer-call:decline:param-marker:{i}:{ExprForm(value)}:param={Expr.KindOf(shape.Parameters[i])}/{_mem.SpecialTypeCategory(shape.Parameters[i])}");
                return false;
            }
        }
        if (!EmitManagedCall(ctx, methodIndex, specIndex, null))
        {
            Counter("arm64-methodpointer-call:decline:emit");
            return false;
        }
        Counter($"arm64-methodpointer-call:emitted:static={(shape.IsStatic ? "yes" : "no")}"
            + $":params{Math.Min(shape.Parameters.Count, 9)}:ret={Expr.KindOf(shape.ReturnType)}");
        return true;
    }

    private void EmitCallParam(EmitContext ctx, TypeSignature pt, Arm64NamedCall.ArgAlloc alloc)
    {
        if (pt is ByReferenceTypeSignature br)
        {
            var e = alloc.Place == Arm64NamedCall.ArgPlace.XReg ? GetRegRaw(alloc.Index) : LoadStackSlot(alloc.Index - _spDelta, 8, false);
            if (e is StackAddrPlaceholder sp)
            {
                var loc = BindStackStruct(ctx, sp.Key, br.BaseType);
                ctx.IL.Add(CilOpCodes.Ldloca, loc);
                return;
            }
            if (TryDynamicBufferLocal(e, out var bufferLocal, out _))
            {
                ctx.IL.Add(CilOpCodes.Ldloca, bufferLocal);
                return;
            }
            if (e is AddressExpr || e.Type is ByReferenceTypeSignature)
            {
                e.Emit(ctx);
                return;
            }
            if (e is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
                new AddressExpr(e).Emit(ctx);
            else
                e.Emit(ctx);
            return;
        }
        if (IsHfa(pt, out var count, out var isD))
        {
            if (alloc.Place == Arm64NamedCall.ArgPlace.VReg)
            {
                var lanes = new Expr[count];
                for (var c = 0; c < count; c++) lanes[c] = GetRegRaw(32 + alloc.Index + c);
                EmitStructFromLanes(ctx, pt, lanes, isD ? 8 : 4);
                return;
            }
            Counter("arm64-call:param-stack-hfa");
            var loc = BindStackStruct(ctx, alloc.Index - _spDelta, pt);
            ctx.IL.Add(CilOpCodes.Ldloc, loc);
            return;
        }
        if (MethodShape.IsFloat(pt))
        {
            if (alloc.Place == Arm64NamedCall.ArgPlace.Stack) Counter("arm64-call:param-stack-v");
            var e = alloc.Place == Arm64NamedCall.ArgPlace.VReg
                ? GetRegRaw(32 + alloc.Index)
                : LoadStackSlot(alloc.Index - _spDelta, Expr.KindOf(pt) == ValueKind.R8 ? 8 : 4, true);
            Expr.EmitAs(ctx, e, pt);
            return;
        }
        if (alloc.Place == Arm64NamedCall.ArgPlace.Stack && Expr.KindOf(pt) == ValueKind.Struct)
        {
            Counter("arm64-call:param-stack-struct");
            var sloc = BindStackStruct(ctx, alloc.Index - _spDelta, pt);
            ctx.IL.Add(CilOpCodes.Ldloc, sloc);
            return;
        }
        if (alloc.Place == Arm64NamedCall.ArgPlace.Stack) Counter($"arm64-call:param-stack-x:kind{Expr.KindOf(pt)}");
        var x = alloc.Place == Arm64NamedCall.ArgPlace.XReg
            ? GetRegRaw(alloc.Index)
            : LoadStackSlot(alloc.Index - _spDelta, Expr.KindOf(pt) == ValueKind.I4 ? 4 : 8, false);
        if (Expr.KindOf(pt) == ValueKind.Native && x is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } u } && FunctionPointer(u) is { } fn)
        {
            ctx.IL.Add(CilOpCodes.Ldftn, fn);
            return;
        }
        if (pt.FullName == "System.RuntimeTypeHandle" && x is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
            && _stubs.ToSig(_module, tu.Index) is { } ts)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, ts.ToTypeDefOrRef());
            return;
        }
        if (pt.FullName == "System.RuntimeFieldHandle"
            && x is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { Kind: MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva } fu }
            && _mem.ResolveFieldRefDescriptor(fu.Index) is { } frDesc)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, frDesc);
            return;
        }
        if (Expr.KindOf(pt) == ValueKind.Struct)
        {
            if (x is StackAddrPlaceholder valSp)
            {
                if (TryFindStackStruct(valSp.Key, out var ss, out var entry) && ss == valSp.Key && SignatureComparer.Default.Equals(entry.Type, pt))
                {
                    ctx.IL.Add(CilOpCodes.Ldloc, entry.Local);
                    return;
                }
                if (_slots.TryGetValue(valSp.Key, out var s0))
                {
                    if (s0 is StructChunkExpr { Offset: 0 } sc && sc.Source.Type is not null && SignatureComparer.Default.Equals(sc.Source.Type, pt))
                    {
                        sc.Source.Emit(ctx);
                        return;
                    }
                    if (s0.Type is not null && SignatureComparer.Default.Equals(s0.Type, pt))
                    {
                        s0.Emit(ctx);
                        return;
                    }
                }
                var tmpLoc = BindStackStruct(ctx, valSp.Key, pt);
                ctx.IL.Add(CilOpCodes.Ldloc, tmpLoc);
                return;
            }
            if (x is AddressExpr ae)
            {
                Expr.EmitAs(ctx, ae.Target, pt);
                return;
            }
            if (x.Kind is ValueKind.I4 or ValueKind.I8 && TryEmitUnpackedSmallStruct(ctx, pt, x))
                return;
        }
        CountStackAddrConsumer("call-param", x, pt);
        if (Expr.KindOf(pt) is ValueKind.Native or ValueKind.I8 or ValueKind.I4
            && TryEmitBoundStackAddr(ctx, x))
        {
            if (Expr.KindOf(pt) == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
            return;
        }
        Expr.EmitAs(ctx, x, pt);
        if (x.Kind == ValueKind.Ref && Expr.KindOf(pt) == ValueKind.Ref
            && x.Type is not null && _mem.IsStrictDerivedFrom(_mem.TypeDefOf(pt), _mem.TypeDefOf(x.Type)))
            ctx.IL.Add(CilOpCodes.Castclass, pt.ToTypeDefOrRef());
    }

    private void EmitStructFromLanes(EmitContext ctx, TypeSignature type, Expr[] lanes, int elemSize) =>
        PackedFloatHelpers.EmitStructFromFloatLanes(ctx, type, lanes, elemSize, _mem, NewLocal, SameValue);

    private void EmitReturn(EmitContext ctx)
    {
        var ret = _shape.ReturnType;
        if (ret is ByReferenceTypeSignature brRet)
        {
            var rv = GetRegRaw(0);
            if (rv is AddressExpr || rv.Type is ByReferenceTypeSignature) rv.Emit(ctx);
            else if (rv is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr) new AddressExpr(rv).Emit(ctx);
            else new AddressExpr(new LocalExpr(NewLocal(brRet.BaseType))).Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        var k = Expr.KindOf(ret);
        if (k == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
        if (IsHfa(ret, out var count, out var isD))
        {
            var lanes = Enumerable.Range(0, count).Select(i => GetRegRaw(32 + i)).ToArray();
            EmitStructFromLanes(ctx, ret, lanes, isD ? 8 : 4);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        if (_retBuf is not null && !IsHfa(ret, out _, out _) && _shape.HasReturnBuffer)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, _retBuf);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        var retVal = GetRegRaw(MethodShape.IsFloat(ret) ? 32 : 0);
        if (retVal is AddressExpr { Target: ThisStructExpr } && k is not ValueKind.Struct and not ValueKind.Native)
            retVal = new NativeExpr("this_addr", k);
        if (k == ValueKind.Struct && retVal.Kind is ValueKind.I4 or ValueKind.I8 && TryEmitUnpackedSmallStruct(ctx, ret, retVal))
        {
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        CountStackAddrConsumer("return", retVal, ret);
        if (k is ValueKind.Native or ValueKind.I8 or ValueKind.I4
            && TryEmitBoundStackAddr(ctx, retVal))
        {
            if (k == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
        }
        else Expr.EmitAs(ctx, retVal, ret);
        ctx.IL.Add(CilOpCodes.Ret);
    }

    public void EmitDefaultReturn(EmitContext ctx)
    {
        var k = Expr.KindOf(_shape.ReturnType);
        switch (k)
        {
            case ValueKind.Void: break;
            case ValueKind.I4: ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            case ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
            case ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
            case ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
            case ValueKind.Ref: ctx.IL.Add(CilOpCodes.Ldnull); break;
            default: ctx.IL.Add(CilOpCodes.Ldloc, NewLocal(_shape.ReturnType)); break;
        }
        ctx.IL.Add(CilOpCodes.Ret);
    }

    private void EmitFourCallNativeArgs(EmitContext ctx)
    {
        if (Enumerable.Range(0, 4).Any(i => _regs.TryGetValue(i, out var a) && a is StackAddrPlaceholder))
            Counter("arm64-stackaddr-callnative-args:"
                + string.Join(",", Enumerable.Range(0, 4).Select(i =>
                    _regs.TryGetValue(i, out var a)
                        ? $"{a.GetType().Name}/{a.Kind}/{_mem.SpecialTypeCategory(a.Type)}"
                            + (a is MarkerExpr am ? $"/{am.Marker}" : "")
                        : "none")));
        for (var i = 0; i < 4; i++)
        {
            if (_regs.TryGetValue(i, out var e) && !e.IsMarker)
            {
                CountStackAddrConsumer($"callnative-arg{i}", e, _f.Int64);
                if (!TryEmitBoundStackAddr(ctx, e, allowContent: true))
                    Expr.EmitAs(ctx, e, _f.Int64);
            }
            else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
        }
    }

    private void ClobberVolatiles()
    {
        for (var r = 0; r <= 18; r++) _regs.Remove(r);
        for (var r = 32; r <= 39; r++) _regs.Remove(r);
        for (var r = 48; r <= 63; r++) _regs.Remove(r);
    }

    private bool IsExceptionType(TypeSignature? type)
    {
        if (type is null) return false;
        var current = _mem.TypeDefOf(type);
        var seen = new HashSet<int>();
        while ((uint)current < (uint)_sym.Metadata.TypeDefinitions.Length && seen.Add(current))
        {
            if (_stubs.GetTypeDef(current) is { FullName: "System.Exception" }) return true;
            var def = _sym.Metadata.TypeDefinitions[current];
            if (def.ParentIndex < 0 || !_sym.Registration.TryGetType(def.ParentIndex, out var parent)) break;
            current = _sym.Names.ResolveTypeDefIndex(parent);
        }
        return false;
    }

    private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
    {
        if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
            || sig.ParameterTypes[0].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
            || sig.ParameterTypes[1].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I) return null;
        if (resolved.DeclaringType is { } dt && dt.FullName == obj.Type.FullName) return null;
        return new MemberReference(obj.Type.ToTypeDefOrRef(), ".ctor", sig);
    }

    private IMethodDescriptor? FunctionPointer(MetadataUsage u) => u.Kind switch
    {
        MetadataUsageKind.MethodDef => _stubs.MethodRefFor(_module, u.Index),
        MetadataUsageKind.MethodRef when (uint)u.Index < (uint)_sym.Registration.MethodSpecs.Count =>
            _stubs.MethodRefFor(_module, _sym.Registration.MethodSpecs[u.Index].MethodDefinitionIndex, u.Index),
        _ => null,
    };

    private bool IsHfa(TypeSignature type, out int count, out bool isDouble)
    {
        count = 0; isDouble = false;
        if (type is ByReferenceTypeSignature || Expr.KindOf(type) != ValueKind.Struct) return false;
        var td = _mem.TypeDefOf(type);
        if (td < 0) return false;
        var fields = _mem.FieldsOf(td).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count is 0 or > 4) return false;
        var firstKind = Expr.KindOf(_stubs.ToSig(_module, fields[0].TypeIndex));
        if (firstKind is not (ValueKind.R4 or ValueKind.R8)) return false;
        foreach (var f in fields)
            if (Expr.KindOf(_stubs.ToSig(_module, f.TypeIndex)) != firstKind) return false;
        count = fields.Count;
        isDouble = firstKind == ValueKind.R8;
        return true;
    }

}
