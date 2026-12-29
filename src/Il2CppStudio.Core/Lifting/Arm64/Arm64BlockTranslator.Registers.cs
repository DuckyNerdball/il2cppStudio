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
    private Expr GetReg(in Arm64RegisterOperand rop)
    {
        if (rop.IsZeroRegister) return new ConstExpr(0, rop.Value.Kind == Arm64RegisterKind.W ? ValueKind.I4 : ValueKind.I8);
        return NarrowIfW(rop, GetRegRaw(Arm64Lifter.RegKey(rop)));
    }

    private Expr GetRegRaw(int key)
    {
        if (key < 0) return new ConstExpr(0, ValueKind.I8);
        if (_regs.TryGetValue(key, out var e)) return e;
        // Rank why a register has no proven value: never seeded at
        // entry, live-in but no predecessor exit carried it (join
        // decline or unemitted back-edge), or not live-in at all
        // (defined in this block by an unmodeled instruction or a
        // call clobber). Generic forms only.
        if (Diagnostics.ShapeCounters.Enabled)
        {
            var block = _currentBlock;
            var ctxClass = block is null ? "noblock"
                : ReferenceEquals(block, _entryBlock) ? "entry"
                : !block.LiveIn.Contains(key) ? "notlivein"
                : block.Predecessors.All(_exit.ContainsKey) ? "livein-alldone"
                : "livein-partial";
            var exitVals = block is null ? 0
                : block.Predecessors.Count(p => _exit.TryGetValue(p, out var ex) && ex.ContainsKey(key));
            Counter($"arm64-unknown-reg:cls={(key >= 32 ? "vector" : key <= 7 ? $"arg{key}" : key is >= 19 and <= 28 ? "callee-saved" : "other")}"
                + $":ctx={ctxClass}:preds{(block?.Predecessors.Count ?? 0)}:exitvals{exitVals}"
                + $":insn={(_curInsns is { } ci && (uint)_curInsnIdx < (uint)ci.Count ? ci[_curInsnIdx].Ins.Mnemonic.ToString().ToLowerInvariant() : "none")}");
            // Origin ranking for the vector/arg0 residue: the last
            // native event that could have defined the register in
            // this block and in each predecessor (a call clobber, a
            // definition the translator did not model, or nothing
            // at all, which points at entry seeding). Prologue
            // callee-save stores are boilerplate noise and skipped.
            var useInsn = _curInsns is { } ci3 && (uint)_curInsnIdx < (uint)ci3.Count
                ? ci3[_curInsnIdx].Ins.Mnemonic : Arm64Mnemonic.Invalid;
            if ((key >= 32 || key == 0) && block is not null
                && useInsn is not (Arm64Mnemonic.STP or Arm64Mnemonic.STR or Arm64Mnemonic.STUR))
            {
                var regClass = key >= 40 && key <= 47 ? "vector-callee"
                    : key >= 32 ? "vector-volatile" : "arg0";
                var regIndex = key == 32 ? "v0"
                    : key is >= 33 and <= 35 ? "v1-3"
                    : key is >= 36 and <= 39 ? "v4-7"
                    : key is >= 40 and <= 47 ? "v8-15"
                    : key >= 48 ? "v16-31" : "x0";
                var predEvents = block.Predecessors.Count == 0 ? "entry"
                    : string.Join("+", block.Predecessors
                        .Select(p => LastRegEvent(p, key, int.MaxValue)
                            + (ReferenceEquals(p, _entryBlock) ? "-entrypred" : ""))
                        .Distinct().Order());
                Counter($"arm64-unknown-origin:cls={regClass}:reg={regIndex}:ctx={ctxClass}"
                    + $":insn={useInsn.ToString().ToLowerInvariant()}"
                    + $":cur={LastRegEvent(block, key, _curInsnIdx)}:pred={predEvents}"
                    + $":lastcall={LastCallClass(block, _curInsnIdx)}"
                    + (key == 0 && ctxClass == "entry"
                        ? $":static={(_shape.IsStatic ? "yes" : "no")}:params{Math.Min(_shape.Parameters.Count, 9)}"
                          + $":retbuf={(_shape.HasReturnBuffer ? "yes" : "no")}:retkind={Expr.KindOf(_shape.ReturnType)}"
                          + $":valuedecl={(_shape.DeclaringIsValueType ? "yes" : "no")}"
                        : ""));
            }
            return new NativeExpr(key >= 32 ? $"v{key - 32}" : $"x{key}")
            {
                Producer = "unknown-register",
                ProducerDetail = (key >= 32 ? "vector"
                    : key <= 7 ? $"arg{key}"
                    : key == 8 ? "indirect-result"
                    : key is >= 19 and <= 28 ? "callee-saved"
                    : key == 29 ? "frame"
                    : key == 30 ? "link"
                    : "caller-saved") + $":ctx={ctxClass}:exitvals{exitVals}"
                    + $":insn={(_curInsns is { } ci2 && (uint)_curInsnIdx < (uint)ci2.Count ? ci2[_curInsnIdx].Ins.Mnemonic.ToString().ToLowerInvariant() : "none")}",
            };
        }
        return new NativeExpr(key >= 32 ? $"v{key - 32}" : $"x{key}")
        {
            Producer = "unknown-register",
            ProducerDetail = key >= 32 ? "vector"
                : key <= 7 ? $"arg{key}"
                : key == 8 ? "indirect-result"
                : key is >= 19 and <= 28 ? "callee-saved"
                : key == 29 ? "frame"
                : key == 30 ? "link"
                : "caller-saved",
        };
    }

    // The last native event in a block that defines or clobbers a
    // register, as a generic class: a call clobber for volatile
    // registers, the defining mnemonic otherwise, or none when the
    // block never writes it (the value, if any, came from entry
    // seeding or an earlier block).
    private string LastRegEvent(Arm64Block block, int key, int beforeIdx)
    {
        if (_curInsns is not { } insns) return "noinsns";
        var volatileReg = key <= 18 || (key >= 32 && key <= 39) || key >= 48;
        var last = "none";
        var defs = new List<int>(2);
        var reads = new List<int>(4);
        for (var i = block.Start; i < Math.Min(block.End, beforeIdx); i++)
        {
            var ins = insns[i].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if (volatileReg) last = "call";
                continue;
            }
            defs.Clear();
            reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (defs.Contains(key))
                last = "def-" + ins.Mnemonic.ToString().ToLowerInvariant();
        }
        return last;
    }

    // Identity class of the last call in a block before an index:
    // a proven helper kind, a runtime export name, another export,
    // an unnamed direct target, or an indirect call. Whether the
    // call was elided boilerplate that preserves its argument
    // register or a real call whose return the model dropped
    // decides if an unknown register after it can be recovered.
    private string LastCallClass(Arm64Block block, int beforeIdx)
    {
        if (_curInsns is not { } insns) return "noinsns";
        for (var i = Math.Min(block.End, beforeIdx) - 1; i >= block.Start; i--)
        {
            var ins = insns[i].Ins;
            if (ins.Mnemonic == Arm64Mnemonic.BLR) return "indirect";
            if (ins.Mnemonic != Arm64Mnemonic.BL) continue;
            var targetVa = Arm64Lifter.BranchTarget(insns[i].Address, ins, 0);
            var helperKind = _helpers?.KindOf(targetVa);
            if (helperKind is { } hk && hk != Runtime.RuntimeHelperKind.Unknown)
                return "helper-" + hk;
            var detected = ClassifyNativeHelper(targetVa);
            if (detected != Arm64HelperKind.Unknown)
                return "detected-" + detected;
            if (ClassifyGuardHelper(targetVa) == Arm64HelperKind.ClassInit)
                return "detected-ClassInit";
            var name = _symbolNames?.GetValueOrDefault(targetVa)
                ?? _helpers?.ExportNames.GetValueOrDefault(targetVa);
            return name is null ? "sub"
                : name.StartsWith("il2cpp_", StringComparison.Ordinal) ? name
                : "other-export";
        }
        return "none";
    }

    private Expr NarrowIfW(in Arm64RegisterOperand rop, Expr e)
    {
        if (rop.Value.Kind == Arm64RegisterKind.W && e is StructChunkExpr sc && sc.Source.Type is not null
            && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var scTd
            && _mem.StructField(sc.Source, scTd, sc.Offset, desiredSize: 4) is { } scField
            && (scField.Type is null || _mem.ValueSize(scField.Type) <= 4))
            return scField;
        if (rop.Value.Kind == Arm64RegisterKind.W && e.Kind == ValueKind.Struct && e.Type is not null
            && _mem.TypeDefOf(e.Type) is >= 0 and var std && _mem.StructField(e, std, 0, desiredSize: 4) is { } f0
            && (f0.Type is null || _mem.ValueSize(f0.Type) <= 4))
            return f0;
        if (rop.Value.Kind != Arm64RegisterKind.W || e.Kind != ValueKind.I8 || e is StructChunkExpr) return e;
        if (e is ConstExpr c) return new ConstExpr(unchecked((int)c.Value), ValueKind.I4, c.FromFloatBits);
        return new ConvExpr(e, _f.Int32);
    }

    private void SetReg(int key, Expr value)
    {
        if (key < 0 || key == 99) return;
        _regs[key] = value;
        if (value is MarkerExpr or ArgExpr) _lastRemat[key] = value; else _lastRemat.Remove(key);
    }

    private Expr ReadOpOrImm(in Arm64Instruction ins, int idx)
    {
        var op = ins.GetOperand(idx);
        if (op.Kind == Arm64OperandKind.Register) return GetReg((Arm64RegisterOperand)op);
        if (op.Kind == Arm64OperandKind.Immediate)
        {
            var imm = (Arm64ImmediateOperand)op;
            return imm.IsFloat ? new FloatExpr(imm.ValueAsFloat, true) : new ConstExpr(imm.Value, ValueKind.I4);
        }
        return new ConstExpr(0, ValueKind.I4);
    }

    private Expr ReadShifted(in Arm64Instruction ins, int idx)
    {
        var baseVal = ReadOpOrImm(ins, idx);
        if (ins.OperandCount > idx + 1)
        {
            var extra = ins.GetOperand(idx + 1);
            if (extra.Kind == Arm64OperandKind.Shift)
            {
                var sh = (Arm64ShiftOperand)extra;
                if (sh.Amount > 0)
                {
                    if (sh.ShiftKind == Arm64ShiftKind.LSR
                        && baseVal is UnaryExpr { Op.Code: CilCode.Not, Operand: var notInner }
                        && ((sh.Amount == 31 && notInner.Kind == ValueKind.I4) || (sh.Amount == 63 && notInner.Kind == ValueKind.I8)))
                        return new CompareExpr(Condition.Ge, notInner, ZeroLike(notInner));
                    if (baseVal is ConstExpr c)
                        return new ConstExpr(sh.ShiftKind == Arm64ShiftKind.LSL ? c.Value << sh.Amount
                            : sh.ShiftKind == Arm64ShiftKind.ASR ? c.Value >> sh.Amount
                            : unchecked((long)((ulong)c.Value >>> sh.Amount)), c.Kind);
                    var k = baseVal.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
                    var cilShift = sh.ShiftKind == Arm64ShiftKind.LSL ? CilOpCodes.Shl
                        : sh.ShiftKind == Arm64ShiftKind.ASR ? CilOpCodes.Shr
                        : CilOpCodes.Shr_Un;
                    return new BinaryExpr(cilShift, baseVal, new ConstExpr(sh.Amount, ValueKind.I4), k);
                }
            }
            else if (extra.Kind == Arm64OperandKind.Extend)
            {
                var ext = (Arm64ExtendOperand)extra;
                if (ext.Amount > 0)
                {
                    if (baseVal is ConstExpr c)
                        return new ConstExpr(c.Value << ext.Amount, ValueKind.I8);
                    var extended = baseVal.Kind == ValueKind.I8 ? baseVal : new ConvExpr(baseVal, _f.Int64);
                    return new BinaryExpr(CilOpCodes.Shl, extended, new ConstExpr(ext.Amount, ValueKind.I4), ValueKind.I8);
                }
            }
        }
        return baseVal;
    }

    private static int RegOp(in Arm64Instruction ins, int idx) => Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(idx));

    private static long ImmOp(in Arm64Instruction ins, int idx) => ((Arm64ImmediateOperand)ins.GetOperand(idx)).Value;

    private static Expr ZeroLike(Expr e) => e.Kind is ValueKind.R4 or ValueKind.R8 ? new FloatExpr(0, e.Kind == ValueKind.R4) : new ConstExpr(0, e.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);

    private static bool IsBranch(in Arm64Instruction ins) => ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BR;

    private static int LoadStoreSize(Arm64Mnemonic m, in Arm64RegisterOperand rop) => m switch
    {
        Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRSB or Arm64Mnemonic.STRB or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURSB or Arm64Mnemonic.STURB => 1,
        Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSH or Arm64Mnemonic.STRH or Arm64Mnemonic.LDURH or Arm64Mnemonic.LDURSH or Arm64Mnemonic.STURH => 2,
        Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDURSW => 4,
        _ when rop.Value.Kind == Arm64RegisterKind.W => 4,
        _ when rop.Value.Kind >= Arm64RegisterKind.VScalar => rop.Value.VKind switch
        {
            Arm64RegisterVKind.B => 1,
            Arm64RegisterVKind.H => 2,
            Arm64RegisterVKind.S => 4,
            Arm64RegisterVKind.Q => 16,
            _ => 8,
        },
        _ => 8,
    };

    private bool IsPrologueCalleeSaveStore(in Arm64MemoryAccessorAny acc, in Arm64RegisterOperand reg, int extraDisp)
    {
        if (!_inPrologue || acc.BaseRegister.Kind != Arm64RegisterKind.SP || acc.HasIndexRegister) return false;
        var isCalleeReg = (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is >= 19 and <= 30)
            || (reg.Value.Kind == Arm64RegisterKind.VScalar && reg.Value.VKind == Arm64RegisterVKind.D && reg.Value.Index is >= 8 and <= 15);
        if (!isCalleeReg) return false;
        var key = Arm64Lifter.RegKey(reg);
        if (_regs.ContainsKey(key)) return false;
        // Slot key against the pre-instruction SP delta, matching the
        // epilogue load's key: a pre-index store addresses SP+immediate,
        // and the writeback moves SP only after the store.
        var disp = (long)acc.Immediate + extraDisp;
        _calleeSaveSlots.Add((disp - _spDelta, key));
        return true;
    }

    private bool IsEpilogueCalleeSaveLoad(in Arm64MemoryAccessorAny acc, in Arm64RegisterOperand reg, int extraDisp)
    {
        if (acc.BaseRegister.Kind != Arm64RegisterKind.SP || acc.HasIndexRegister) return false;
        if (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is 29 or 30) return true;
        var isCalleeReg = (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is >= 19 and <= 30)
            || (reg.Value.Kind == Arm64RegisterKind.VScalar && reg.Value.VKind == Arm64RegisterVKind.D && reg.Value.Index is >= 8 and <= 15);
        if (!isCalleeReg) return false;
        var key = Arm64Lifter.RegKey(reg);
        var slot = (long)acc.Immediate + extraDisp - _spDelta;
        return _calleeSaveSlots.Contains((slot, key));
    }

    private bool TryEmitVTableCall(EmitContext ctx, Expr targetExpr, bool multiPred)
    {
        if (targetExpr is not MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } obj } mkt)
        {
            Counter($"arm64-call:indirect:not-vtable:expr{targetExpr.GetType().Name}:marker{(targetExpr is MarkerExpr mm ? mm.Marker.ToString() : "-")}:kind{targetExpr.Kind}");
            if (targetExpr is MarkerExpr { Marker: MarkerKind.Klass, Base: { } kobj } km)
            {
                Counter($"arm64-call:indirect:klass-target:obj{kobj.GetType().Name}/{kobj.Kind}:td{(km.Index >= 0 ? "yes" : "no")}:x0same{(ReferenceEquals(GetRegRaw(0), kobj) ? "yes" : "no")}");
            }
            if (targetExpr is FieldExpr fe)
            {
                Counter($"arm64-call:indirect:field-target:field{(fe.Field.Name?.ToString() is var fn && fn is "method_ptr" or "invoke_impl" or "method" or "m_target" ? fn : "other")}:inst{fe.Instance.GetType().Name}");
                var rx0 = GetRegRaw(0);
                Counter($"arm64-call:indirect:delegate-x0:{rx0.GetType().Name}{(rx0 is FieldExpr rfe ? "/" + (rfe.Field.Name?.ToString() is var rfn && rfn is "m_target" or "method_ptr" or "invoke_impl" ? rfn : "other") + ":sameInst" + (SameValue(rfe.Instance, fe.Instance) ? "yes" : "no") : "")}:x1{GetRegRaw(1).GetType().Name}");
            }
            return false;
        }
        var curX0 = GetRegRaw(0);
        if (multiPred && curX0 is not NativeExpr && curX0.Kind == ValueKind.Ref && !ReferenceEquals(curX0, obj))
            obj = curX0;
        var td = _mem.TypeDefOf(obj.Type);
        if (td < 0 && mkt.Base?.Type is { } bt) td = _mem.TypeDefOf(bt);
        // The klass marker the entry was loaded through carries the
        // receiver's declared type even when the object expression lost
        // its type (join, spill): that identity is the slot's proof base.
        if (td < 0 && mkt.Usage is { Kind: MetadataUsageKind.TypeInfo, Index: >= 0 } usageTd)
            td = usageTd.Index;
        var vtCount = td >= 0 && td < _sym.Metadata.TypeDefinitions.Length ? _sym.Metadata.TypeDefinitions[td].VtableCount : -1;
        // Encoded entries with no usage tag (interface-region slots of a
        // declared base) resolve through the hierarchy slot search: a
        // method carrying exactly this slot, never a neighbouring one.
        var resolved = td >= 0 ? VTableResolver.Resolve(_sym.Metadata, td, mkt.Index, _sym.Registration, _sym.Names) : null;
        if (!Arm64NamedCall.SlotProven(mkt.Index, vtCount, resolved is not null))
            resolved = null;
        if (resolved is null && td >= 0 && td < _sym.Metadata.TypeDefinitions.Length)
        {
            var tdef = _sym.Metadata.TypeDefinitions[td];
            var enc = mkt.Index >= 0 && mkt.Index < tdef.VtableCount ? _sym.Metadata.VTableMethods[tdef.VtableStart + mkt.Index] : 0;
            Counter($"arm64-call:indirect:vtable-decline-fallback:{(VTableResolver.Resolve(_sym.Metadata, td, mkt.Index, _sym.Registration, _sym.Names) is null ? "no" : "yes")}");
            Counter($"arm64-call:indirect:vtable-decline:iface{(tdef.IsInterface ? "yes" : "no")}:enc{(enc == 0 ? "zero" : $"usage{(enc >> 29) & 7}")}:slotBucket{(mkt.Index <= 8 ? mkt.Index.ToString() : "large")}");
        }
        Counter($"arm64-call:indirect:vtable:td{(td >= 0 ? "yes" : "no")}:slotIn{(mkt.Index >= 0 && mkt.Index < vtCount ? "yes" : "no")}:resolved{(resolved is null ? "no" : "yes")}:obj{obj.GetType().Name}/{obj.Kind}:usageTd{(mkt.Usage is { Index: >= 0 } ? "yes" : "no")}");
        if (resolved is not { } vt) return false;
        var emitted = EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, obj);
        if (!emitted) Counter("arm64-call:indirect:vtable-emit-fail");
        return emitted;
    }

    private (int MethodIndex, int SpecIndex) ResolveInterfaceSlotMethod(int ifaceTd, int slot)
    {
        if ((uint)ifaceTd >= (uint)_sym.Metadata.TypeDefinitions.Length) return (-1, -1);
        var def = _sym.Metadata.TypeDefinitions[ifaceTd];
        // Only an interface's own slot table proves dispatch identity; a
        // positional guess (method start + slot) on a slot mismatch would
        // name a method the binary never proved. Exactly one method may
        // carry the slot: a second claimant is ambiguity, not a tie to
        // break by order.
        if (!def.IsInterface || slot < 0 || slot >= def.MethodCount) return (-1, -1);
        var found = -1;
        for (var m = 0; m < def.MethodCount; m++)
        {
            var mi = def.MethodStart + m;
            if ((uint)mi >= (uint)_sym.Metadata.Methods.Length || _sym.Metadata.Methods[mi].Slot != slot)
                continue;
            if (found >= 0) return (-1, -1);
            found = mi;
        }
        return (found, -1);
    }

    /// <summary>
    /// Emit a collapsed interface-offset diamond as the managed interface
    /// call it proves. The collapse established the dispatch shape and
    /// slot; emission re-proves the remaining legs against live register
    /// state: the compare register still carries the interface klass
    /// marker, a restored receiver is a typed reference (never a native
    /// or marker value), and a generic interface's instantiation is
    /// proven by the marker's type usage or by the receiver's type.
    /// Any leg missing declines to the caller's visible residue.
    /// </summary>
    private bool TryEmitInterfaceDiamondCall(EmitContext ctx, Arm64Block? curBlock, int callReg)
    {
        if (curBlock?.InterfaceCall is not { } ic || callReg != ic.CallReg) return false;
        var markerExpr = curBlock is not null && _interfaceMarkers.TryGetValue(curBlock, out var snapshot)
            ? snapshot
            : GetRegRaw(ic.IfaceReg);
        if (markerExpr is not MarkerExpr { Index: >= 0 and var ifaceTd } marker)
        {
            Counter($"arm64-iface-diamond:emit-decline:marker:{markerExpr.GetType().Name}/{markerExpr.Kind}");
            return false;
        }
        var receiver = GetRegRaw(0);
        if (ic.ReceiverReg >= 0
            && (receiver.Kind != ValueKind.Ref || receiver.Type is null
                || receiver is NativeExpr or MarkerExpr or ConstExpr))
        {
            Counter("arm64-iface-diamond:emit-decline:receiver");
            return false;
        }
        if ((uint)ifaceTd >= (uint)_sym.Metadata.TypeDefinitions.Length) return false;
        IReadOnlyList<TypeSignature>? classArgs = null;
        if (_sym.Metadata.TypeDefinitions[ifaceTd].GenericContainerIndex >= 0)
        {
            if (marker.Usage is { Kind: MetadataUsageKind.TypeInfo } usage
                && _stubs.ToSig(_module, usage.Index) is GenericInstanceTypeSignature instantiation
                && _mem.TypeDefOf(instantiation) == ifaceTd)
                classArgs = instantiation.TypeArguments.ToList();
            else if (receiver.Type is null
                || _mem.InstantiateAgainstBase(receiver.Type, ifaceTd) is null)
            {
                Counter("arm64-iface-diamond:emit-decline:generic");
                return false;
            }
        }
        var (ifaceMi, ifaceSpec) = ResolveInterfaceSlotMethod(ifaceTd, ic.Slot);
        if (ifaceMi < 0)
        {
            Counter("arm64-iface-diamond:emit-decline:slot");
            return false;
        }
        if (!EmitManagedCall(ctx, ifaceMi, ifaceSpec, receiver, classArgs))
        {
            Counter("arm64-iface-diamond:emit-decline:emit");
            return false;
        }
        Counter($"arm64-call:indirect:interface-diamond:{(ic.SkipAddVa != 0 ? "variant" : "classic")}:{(ic.IsTail ? "tail-br" : "blr")}:slot{(ic.Slot <= 8 ? ic.Slot.ToString() : "large")}");
        return true;
    }

    /// <summary>
    /// Delegate dispatch proof: the call target is the <c>invoke_impl</c>
    /// field of a delegate instance, x0 carries the same instance's
    /// <c>method_code</c> field, and the hidden method-info position
    /// carries its <c>method</c> field. All three legs naming one receiver
    /// prove the call is that delegate's <c>Invoke</c>; any leg missing or
    /// naming another instance declines to residue.
    /// </summary>
    private bool TryEmitDelegateCall(EmitContext ctx, Expr targetExpr)
    {
        if (targetExpr is not FieldExpr invokeImpl
            || invokeImpl.Field.Name?.ToString() != "invoke_impl")
            return false;
        var receiver = invokeImpl.Instance;
        if (receiver.Kind != ValueKind.Ref || receiver.Type is null
            || receiver is MarkerExpr or NativeExpr or ConstExpr)
            return false;
        if (GetRegRaw(0) is not FieldExpr methodCode
            || methodCode.Field.Name?.ToString() != "method_code"
            || !SameValue(methodCode.Instance, receiver))
        {
            Counter("arm64-call:indirect:delegate-decline:method-code");
            return false;
        }
        var td = _mem.TypeDefOf(receiver.Type);
        if ((uint)td >= (uint)_sym.Metadata.TypeDefinitions.Length) return false;
        var def = _sym.Metadata.TypeDefinitions[td];
        var invoke = -1;
        for (var m = def.MethodStart; m < def.MethodStart + def.MethodCount; m++)
        {
            if ((uint)m >= (uint)_sym.Metadata.Methods.Length) break;
            if (_sym.Metadata.GetString(_sym.Metadata.Methods[m].NameIndex) != "Invoke") continue;
            if (_stubs.GetMethodDef(m) is not { IsStatic: false, DeclaringType.BaseType.FullName: "System.MulticastDelegate" })
                continue;
            if (invoke >= 0) return false;
            invoke = m;
        }
        if (invoke < 0)
        {
            Counter("arm64-call:indirect:delegate-decline:no-invoke");
            return false;
        }
        var generic = receiver.Type as GenericInstanceTypeSignature;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            invoke, -1, forCallSite: true, classArgsOverride: generic?.TypeArguments.ToArray());
        var layout = Arm64NamedCall.Layout(hasReceiver: true,
            shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        var methodAlloc = layout[^1];
        var methodValue = methodAlloc.Place switch
        {
            Arm64NamedCall.ArgPlace.XReg => GetRegRaw(methodAlloc.Index),
            Arm64NamedCall.ArgPlace.Stack => LoadStackSlot(methodAlloc.Index - _spDelta, 8, false),
            _ => null,
        };
        if (methodValue is not FieldExpr methodField
            || methodField.Field.Name?.ToString() != "method"
            || !SameValue(methodField.Instance, receiver))
        {
            Counter("arm64-call:indirect:delegate-decline:method-field");
            return false;
        }
        Counter($"arm64-call:indirect:delegate:params{Math.Min(shape.Parameters.Count, 9)}");
        return EmitManagedCall(ctx, invoke, -1, receiver,
            classArgsOverride: generic?.TypeArguments.ToArray());
    }

    internal Arm64NamedCall.ArgShape ArgShapeOf(TypeSignature pt)
    {
        if (pt is ByReferenceTypeSignature) return new(Arm64NamedCall.ArgClass.Int);
        if (IsHfa(pt, out var count, out var isD))
            return new(Arm64NamedCall.ArgClass.Hfa, count, count * (isD ? 8 : 4), isD ? 8 : 4);
        if (MethodShape.IsFloat(pt)) return new(Arm64NamedCall.ArgClass.Float);
        if (Expr.KindOf(pt) == ValueKind.Struct)
            return new(Arm64NamedCall.ArgClass.Struct, 1, Math.Max(1, _mem.ValueSize(pt)));
        return new(Arm64NamedCall.ArgClass.Int);
    }

    internal static bool TryExtractArrayDataBase(Expr expr, int arrayDataOffset, out Expr? arrayExpr)
    {
        arrayExpr = null;
        if (expr is not BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: var right })
            return false;
        if (right is ConstExpr { Value: var rOff } && rOff == arrayDataOffset && left.Type is SzArrayTypeSignature)
        {
            arrayExpr = left;
            return true;
        }
        if (left is ConstExpr { Value: var lOff } && lOff == arrayDataOffset && right.Type is SzArrayTypeSignature)
        {
            arrayExpr = right;
            return true;
        }
        return false;
    }

    internal Expr? TryResolveEmbeddedArrayElementAddress(Expr expr, int arrayDataOffset)
    {
        if (expr is not BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: var right })
            return null;
        Expr? arrExpr;
        Expr scaled;
        if (TryExtractArrayDataBase(left, arrayDataOffset, out arrExpr))
            scaled = right;
        else if (TryExtractArrayDataBase(right, arrayDataOffset, out arrExpr))
            scaled = left;
        else
            return null;
        if (arrExpr!.Type is not SzArrayTypeSignature sz) return null;
        var elemSize = _mem.ValueSize(sz.BaseType);
        if (elemSize <= 0) return null;
        var idx = ScaledElementIndexProven(scaled, elemSize)
            ?? new BinaryExpr(CilOpCodes.Div, UnwrapIntConvLocal(scaled), new ConstExpr(elemSize, ValueKind.I8), ValueKind.I4);
        return new AddressExpr(new ArrayElementExpr(arrExpr, idx, sz.BaseType));
    }

    private Expr? TryResolveArrayElementAddress(Expr baseExpr, long disp)
    {
        if (disp != _mem.ArrayDataOffset) return null;
        if (baseExpr is not BinaryExpr { Op.Code: CilCode.Add, Left: var arr, Right: var scaled } || arr.Type is not SzArrayTypeSignature sz)
            return null;
        var elemSize = _mem.ValueSize(sz.BaseType);
        var idx = ScaledElementIndexProven(scaled, elemSize);
        if (idx is null && (elemSize & (elemSize - 1)) == 0)
            idx = new BinaryExpr(CilOpCodes.Div, UnwrapIntConvLocal(scaled), new ConstExpr(elemSize, ValueKind.I4), ValueKind.I4);
        return idx is null ? null : new AddressExpr(new ArrayElementExpr(arr, idx, sz.BaseType));
    }


    // The element index behind a scaled byte offset, only when the
    // scaling itself proves it: a constant multiple of the element
    // size, a shift by the element size's power of two, or a product
    // with exactly the element size (either operand order, numeric
    // conversions around the constant or the whole product unwrapped
    // -- the widening conversion the native multiply carries is not
    // part of the index identity). Any other scaled form declines;
    // dividing an unproven offset would invent an index.
    internal static Expr? ScaledElementIndex(Expr scaled, int elemSize)
    {
        if (elemSize <= 0) return null;
        var unwrapped = UnwrapIntConvLocal(scaled);
        if (unwrapped is ConstExpr { Value: var cv })
            return cv >= 0 && cv % elemSize == 0
                ? new ConstExpr(cv / elemSize, ValueKind.I4) : null;
        if (elemSize == 1) return unwrapped;
        if (unwrapped is BinaryExpr { Op.Code: CilCode.Shl, Left: var shL, Right: var shR }
            && UnwrapIntConvLocal(shR) is ConstExpr { Value: >= 1 and <= 5 and var sh }
            && (1 << (int)sh) == elemSize)
            return UnwrapIntConvLocal(shL);
        if (unwrapped is BinaryExpr { Op.Code: CilCode.Mul, Left: var mulL, Right: var mulR })
        {
            if (UnwrapIntConvLocal(mulR) is ConstExpr { Value: var mv } && mv == elemSize)
                return UnwrapIntConvLocal(mulL);
            if (UnwrapIntConvLocal(mulL) is ConstExpr { Value: var mv2 } && mv2 == elemSize)
                return UnwrapIntConvLocal(mulR);
        }
        return null;
    }

    private static Expr UnwrapIntConvLocal(Expr e)
    {
        while (e is ConvExpr c && c.Operand.Kind is ValueKind.I4 or ValueKind.I8 && c.Kind is ValueKind.I4 or ValueKind.I8)
            e = c.Operand;
        return e;
    }

    // The scaled index when the stride operand is a spill/join local
    // whose native register is proven constant (below): the product
    // is index * element-size exactly as the constant-stride form is.
    private Expr? ScaledElementIndexProven(Expr scaled, int elemSize)
    {
        if (ScaledElementIndex(scaled, elemSize) is { } proven) return proven;
        if (UnwrapIntConvLocal(scaled) is not BinaryExpr { Op.Code: CilCode.Mul, Left: var mulL, Right: var mulR })
            return null;
        foreach (var (stride, index) in new[] { (mulL, mulR), (mulR, mulL) })
        {
            if (UnwrapIntConvLocal(stride) is LocalExpr strideLocal)
            {
                if (TryNativeConstLocal(strideLocal, out var strideValue, out var reason)
                    && strideValue == elemSize)
                {
                    Counter("arm64-copy:stride-const-local");
                    return UnwrapIntConvLocal(index);
                }
                Counter($"arm64-copy-decline:stride-const-local:{reason}");
            }
        }
        return null;
    }

    // Native reaching-definition proof for a spill/join local. The
    // local stands for one native register (its join/entry/spill
    // binding); every native definition of that register in the
    // whole function must agree with the claimed form, the register
    // must not be live-in at the entry block (so every path to a
    // use passes a definition first), and a caller-saved register
    // additionally requires no call anywhere (a call clobbers it).
    // Any other definition -- a load, an arithmetic result, a
    // disagreeing constant -- declines: the value at the use is
    // then not proven, however the emitted stores so far look.
    private int? RegForLocal(CilLocalVariable local)
    {
        var regs = new HashSet<int>();
        foreach (var (key, value) in _joinLocals)
            if (value == local) regs.Add(key.Reg);
        foreach (var map in _entryLocals.Values)
            foreach (var (reg, value) in map)
                if (value == local) regs.Add(reg);
        foreach (var (key, value) in _spillLocals)
            if (value == local) regs.Add(key.Reg);
        return regs.Count == 1 ? regs.Single() : null;
    }

    private List<(int Index, string Form, long Value, int Base)> NativeRegDefs(int reg)
    {
        if (_nativeRegDefs.TryGetValue(reg, out var cached)) return cached;
        var defs = new List<(int, string, long, int)>();
        if (_curInsns is not null)
        {
            var defList = new List<int>(2);
            var readList = new List<int>(4);
            for (var i = 0; i < _curInsns.Count; i++)
            {
                var ins = _curInsns[i].Ins;
                if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                {
                    if (reg <= 18) defs.Add((i, "call", 0, -1));
                    continue;
                }
                defList.Clear();
                readList.Clear();
                Arm64Lifter.ClassifyOperands(ins, defList, readList);
                if (!defList.Contains(reg)) continue;
                defs.Add((i, ClassifyNativeDef(ins, reg, out var value, out var baseReg), value, baseReg));
            }
        }
        _nativeRegDefs[reg] = defs;
        return defs;
    }

    private static string ClassifyNativeDef(in Arm64Instruction ins, int reg, out long value, out int baseReg)
    {
        value = 0;
        baseReg = -1;
        if (ins.OperandCount < 2 || ins.GetOperand(0).Kind != Arm64OperandKind.Register
            || RegOp(ins, 0) != reg)
            return "other";
        var dst = (Arm64RegisterOperand)ins.GetOperand(0);
        var isW = dst.Value.Kind == Arm64RegisterKind.W;
        static long ShiftedImm(Arm64Instruction instruction, int idx)
        {
            var imm = ImmOp(instruction, idx);
            if (instruction.OperandCount > idx + 1
                && instruction.GetOperand(idx + 1).Kind == Arm64OperandKind.Shift)
                imm <<= ((Arm64ShiftOperand)instruction.GetOperand(idx + 1)).Amount;
            return imm;
        }
        switch (ins.Mnemonic)
        {
            case Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN
                when ins.GetOperand(1).Kind == Arm64OperandKind.Immediate:
                value = ShiftedImm(ins, 1);
                if (ins.Mnemonic == Arm64Mnemonic.MOVN) value = ~value;
                if (isW) value &= 0xFFFFFFFFL;
                return "const";
            case Arm64Mnemonic.MOV when ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && RegOp(ins, 1) == reg:
                return "self";
            case Arm64Mnemonic.MOV when ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && RegOp(ins, 1) == 31:
                value = 0;
                return "const";
            case Arm64Mnemonic.ORR when ins.OperandCount >= 3
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register && RegOp(ins, 1) == 31
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate:
                value = ShiftedImm(ins, 2);
                if (isW) value &= 0xFFFFFFFFL;
                return "const";
            case Arm64Mnemonic.ORR when ins.OperandCount >= 3
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register && RegOp(ins, 1) == reg
                && ((ins.GetOperand(2).Kind == Arm64OperandKind.Register && RegOp(ins, 2) == reg)
                    || (ins.GetOperand(2).Kind == Arm64OperandKind.Immediate && ImmOp(ins, 2) == 0)):
                return "self";
            case Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
                when ins.OperandCount >= 3
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate:
                var imm = ShiftedImm(ins, 2);
                if (ins.Mnemonic == Arm64Mnemonic.SUB) imm = -imm;
                if (RegOp(ins, 1) == reg)
                {
                    if (imm == 0) return "self";
                    // A 32-bit self-add wraps modulo 2^32, which does
                    // not preserve a byte-offset congruence.
                    if (isW) return "other";
                    value = imm;
                    return "add-self";
                }
                if (RegOp(ins, 1) == 31)
                {
                    value = imm;
                    if (isW) value &= 0xFFFFFFFFL;
                    return "const";
                }
                baseReg = RegOp(ins, 1);
                value = imm;
                return "addr";
            default:
                return "other";
        }
    }

    // Blocks that can reach the current block, itself included.
    private HashSet<Arm64Block> CurrentAncestors()
    {
        var ancestors = new HashSet<Arm64Block>();
        if (_currentBlock is null) return ancestors;
        var stack = new Stack<Arm64Block>();
        stack.Push(_currentBlock);
        while (stack.Count > 0)
        {
            var block = stack.Pop();
            if (!ancestors.Add(block)) continue;
            foreach (var pred in block.Predecessors) stack.Push(pred);
        }
        return ancestors;
    }

    // Definitions that can reach the current use. A definition in
    // a block that cannot reach the use (a callee-save restore in
    // the epilogue, say) never affects the value at the use.
    private List<(int Index, string Form, long Value, int Base)> ReachingDefs(
        List<(int Index, string Form, long Value, int Base)> defs)
    {
        var ancestors = CurrentAncestors();
        if (ancestors.Count == 0) return defs;
        return defs.Where(d => ancestors.Any(b => d.Index >= b.Start && d.Index < b.End))
            .ToList();
    }

    // Every join successor of the current block is reached only
    // through the register's single reaching definition, and that
    // definition dominates the successor: on every path into the
    // join the register holds the value that definition computed,
    // so a typed join local for it is sound. A definition on only
    // one incoming path, a second reaching definition, or a
    // successor the entry cannot reach declines.
    private bool SingleDefDominatesJoinSuccessors(int reg, Arm64Block block)
    {
        if (_entryBlock is null) return false;
        var defs = NativeRegDefs(reg);
        foreach (var succ in block.Successors.Where(s => s.Predecessors.Count > 1))
        {
            var ancestors = new HashSet<Arm64Block>();
            var stack = new Stack<Arm64Block>();
            stack.Push(succ);
            while (stack.Count > 0)
            {
                var b = stack.Pop();
                if (!ancestors.Add(b)) continue;
                foreach (var pred in b.Predecessors) stack.Push(pred);
            }
            if (!ancestors.Contains(_entryBlock)) return false;
            Arm64Block? BlockOf(int index) =>
                ancestors.FirstOrDefault(b => index >= b.Start && index < b.End);
            var reaching = defs.Where(d => BlockOf(d.Index) is not null).ToList();
            if (reaching.Count != 1) return false;
            var defBlock = BlockOf(reaching[0].Index);
            if (defBlock is null || defBlock == succ) return false;
            // Dominators of the successor over its ancestor graph.
            var dom = ancestors.ToDictionary(b => b,
                b => b == _entryBlock
                    ? new HashSet<Arm64Block> { b }
                    : new HashSet<Arm64Block>(ancestors));
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var b in ancestors)
                {
                    if (b == _entryBlock) continue;
                    var preds = b.Predecessors.Where(ancestors.Contains).ToList();
                    if (preds.Count == 0) continue;
                    var next = new HashSet<Arm64Block>(dom[preds[0]]);
                    foreach (var pred in preds.Skip(1)) next.IntersectWith(dom[pred]);
                    next.Add(b);
                    if (!next.SetEquals(dom[b]))
                    {
                        dom[b] = next;
                        changed = true;
                    }
                }
            }
            if (!dom[succ].Contains(defBlock)) return false;
        }
        return true;
    }

    // A constant definition that dominates the current use: every
    // path to the use passes it, so the register holds that
    // constant (or a congruence-preserving move from it) at the
    // use, provided no call clobbers a caller-saved register after
    // the definition on a path to the use.
    private bool DominatingConstDef(int reg, List<(int Index, string Form, long Value, int Base)> defs,
        out long constValue, out string reason)
    {
        constValue = 0;
        reason = "";
        if (_entryBlock is null || _currentBlock is null || _curInsns is null)
        {
            reason = "no-entry";
            return false;
        }
        var ancestors = CurrentAncestors();
        if (!ancestors.Contains(_entryBlock)) { reason = "no-entry-path"; return false; }
        var dom = ancestors.ToDictionary(b => b,
            b => b == _entryBlock ? new HashSet<Arm64Block> { b } : new HashSet<Arm64Block>(ancestors));
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in ancestors)
            {
                if (block == _entryBlock) continue;
                var preds = block.Predecessors.Where(ancestors.Contains).ToList();
                if (preds.Count == 0) continue;
                var next = new HashSet<Arm64Block>(dom[preds[0]]);
                foreach (var pred in preds.Skip(1)) next.IntersectWith(dom[pred]);
                next.Add(block);
                if (!next.SetEquals(dom[block]))
                {
                    dom[block] = next;
                    changed = true;
                }
            }
        }
        Arm64Block? BlockOf(int index) =>
            ancestors.FirstOrDefault(b => index >= b.Start && index < b.End);
        var constDefs = defs.Where(d => d.Form == "const").ToList();
        if (constDefs.Count == 0) { reason = "no-const-def"; return false; }
        (int Index, string Form, long Value, int Base)? dominating = null;
        Arm64Block? defBlock = null;
        foreach (var def in constDefs)
        {
            var block = BlockOf(def.Index);
            if (block is null) continue;
            if (block == _currentBlock && def.Index >= _curInsnIdx) continue;
            if (!dom[_currentBlock].Contains(block)) continue;
            dominating = def;
            defBlock = block;
            break;
        }
        if (dominating is not { } domDef || defBlock is null)
        {
            reason = "no-dominating-const";
            return false;
        }
        if (reg is < 19 or > 28)
        {
            for (var i = 0; i < _curInsns.Count; i++)
            {
                if (_curInsns[i].Ins.Mnemonic is not (Arm64Mnemonic.BL or Arm64Mnemonic.BLR))
                    continue;
                var callBlock = BlockOf(i);
                if (callBlock is null) continue; // cannot reach the use
                if (callBlock == _currentBlock && i >= _curInsnIdx) continue;
                if (callBlock == defBlock && i < domDef.Index) continue;
                if (dom[defBlock].Contains(callBlock) && callBlock != defBlock) continue;
                reason = "caller-saved-call";
                return false;
            }
        }
        constValue = domDef.Value;
        return true;
    }

    private string OtherDefReason((int Index, string Form, long Value, int Base) def) =>
        def.Form == "other" && _curInsns is not null && def.Index < _curInsns.Count
            ? $"def-other-{_curInsns[def.Index].Ins.Mnemonic}"
            : $"def-{def.Form}";

    private bool TryNativeConstLocal(LocalExpr local, out long value, out string reason)
    {
        value = 0;
        reason = "no-reg";
        if (RegForLocal(local.Local) is not { } reg) return false;
        var defs = ReachingDefs(NativeRegDefs(reg));
        if (!DominatingConstDef(reg, defs, out value, out reason)) return false;
        foreach (var def in defs)
        {
            if (def.Form == "self") continue;
            if (def.Form == "const" && def.Value == value) continue;
            reason = OtherDefReason(def);
            return false;
        }
        reason = "";
        return true;
    }

    // The local's register starts at a proven constant on every
    // path to the use and only ever moves by multiples of the
    // modulus (or is
    // rewritten with the same constant): its value is congruent to
    // the initial constant modulo the modulus at every use.
    private bool TryNativeCongruenceLocal(LocalExpr local, int modulus, out long initial, out string reason)
    {
        initial = 0;
        reason = "no-reg";
        if (modulus <= 0 || RegForLocal(local.Local) is not { } reg) return false;
        var defs = ReachingDefs(NativeRegDefs(reg));
        if (!DominatingConstDef(reg, defs, out initial, out reason)) return false;
        foreach (var def in defs)
        {
            switch (def.Form)
            {
                case "self":
                    continue;
                case "const" when def.Value == initial:
                    continue;
                case "add-self" when def.Value % modulus == 0:
                    continue;
                default:
                    reason = OtherDefReason(def);
                    return false;
            }
        }
        reason = "";
        return true;
    }

    // The local's register only ever holds base+offset for one base
    // register and offset, and that address is computed in the
    // current block before the use with the base unredefined since:
    // the local is that field place of the base instance.
    private bool TryNativeAddressLocal(LocalExpr local, out Expr? baseExpr, out long offset, out string reason)
    {
        baseExpr = null;
        offset = 0;
        reason = "no-reg";
        if (RegForLocal(local.Local) is not { } reg) return false;
        var defs = ReachingDefs(NativeRegDefs(reg));
        var addrDefs = defs.Where(d => d.Form == "addr").ToList();
        if (addrDefs.Count == 0) { reason = "no-addr-def"; return false; }
        var baseReg = addrDefs[0].Base;
        offset = addrDefs[0].Value;
        foreach (var def in defs)
        {
            if (def.Form == "self") continue;
            if (def.Form == "addr" && def.Base == baseReg && def.Value == offset) continue;
            reason = OtherDefReason(def);
            return false;
        }
        if (_currentBlock is null) { reason = "no-block"; return false; }
        var currentDef = addrDefs.Where(d => d.Index >= _currentBlock.Start && d.Index < _curInsnIdx)
            .OrderByDescending(d => d.Index).FirstOrDefault();
        if (currentDef.Form is null) { reason = "no-current-def"; return false; }
        // The base instance must be the same value the address was
        // computed from: no redefinition of the base since.
        if (NativeRegDefs(baseReg).Any(d => d.Index > currentDef.Index && d.Index < _curInsnIdx))
        {
            reason = "base-redefined";
            return false;
        }
        baseExpr = GetRegRaw(baseReg);
        reason = "";
        return true;
    }

    // A computed scalar float result was written by a scalar
    // instruction, which zeroes every lane above lane 0; a lane-1
    // read of it is exactly zero. An argument, local, field or
    // call result carries no such proof (its upper lanes are the
    // caller's or a join's), so those decline to residue.
    internal static bool ScalarFloatUpperZero(Expr e) =>
        e.Kind == ValueKind.R4
        && e is FloatExpr or BinaryExpr or UnaryExpr or MathCallExpr
            or ConvExpr or CondSelectExpr;

    // A scalar arm of a mixed packed/scalar vector join spills as
    // the pair (value, 0) only when its upper lanes are proven
    // zero (a computed scalar, or a spill local recorded as such)
    // and a packed arm of the same join already created the pair
    // locals. Converting a pure scalar join breaks consumers the
    // scalar local served, and an unproven scalar's lane 1 is
    // unknown, so both decline to the plain scalar spill.
    internal static bool ScalarPairSpillProven(
        Expr e, bool localUpperZero, bool packedArmSpilled) =>
        packedArmSpilled
        && e.Kind == ValueKind.R4
        && e is not PackedFloatsExpr and not PackedFloat4Expr
        && (ScalarFloatUpperZero(e)
            || e is LocalExpr && localUpperZero);

    private Expr ReadVectorLane(in Arm64RegisterOperand rop)
    {
        var key = Arm64Lifter.RegKey(rop);
        var v = GetRegRaw(key);
        var lane = rop.Value.ElementIndex;
        if (v is PackedFloatsExpr p) return lane == 1 ? p.Lane1 : p.Lane0;
        if (v is VectorConstExpr vc && lane is >= 0 and <= 3) return vc.Lane(lane);
        if (v is StructChunkExpr sc && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var td
            && _mem.StructField(sc.Source, td, sc.Offset + lane * 4) is { } fe)
            return fe;
        if (lane > 0 && ScalarFloatUpperZero(v)) return new FloatExpr(0, true);
        return lane == 0 ? v : new NativeExpr($"v{key - 32}.s[{lane}]", ValueKind.R4);
    }

    private (Expr Lane0, Expr Lane1) ReadTwoFloatLanes(in Arm64RegisterOperand rop)
    {
        if (rop.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed)
        {
            var s = ReadVectorLane(rop);
            return (s, s);
        }
        var v = GetRegRaw(Arm64Lifter.RegKey(rop));
        if (v is PackedFloatsExpr p) return (p.Lane0, p.Lane1);
        if (v is VectorConstExpr vc) return (vc.Lane(0), vc.Lane(1));
        if (v is FloatExpr { Kind: ValueKind.R8 } df)
        {
            var bits = BitConverter.DoubleToInt64Bits(df.Value);
            return (new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)bits)), true),
                new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)(bits >> 32))), true));
        }
        if (v is StructChunkExpr sc && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var td)
        {
            var f0 = _mem.StructField(sc.Source, td, sc.Offset) ?? new FloatExpr(0, true);
            var f1 = _mem.StructField(sc.Source, td, sc.Offset + 4) ?? new FloatExpr(0, true);
            return (f0, f1);
        }
        if (ScalarFloatUpperZero(v)) return (v, new FloatExpr(0, true));
        return (v, new NativeExpr($"{v.Describe()}.y", ValueKind.R4));
    }

    private void SetVectorLane(in Arm64RegisterOperand rop, Expr val)
    {
        var key = Arm64Lifter.RegKey(rop);
        var lane = rop.Value.ElementIndex;
        var cur = _regs.GetValueOrDefault(key);
        Expr lane0 = cur switch
        {
            PackedFloatsExpr p => p.Lane0,
            VectorConstExpr vc => vc.Lane(0),
            null => new FloatExpr(0, true),
            _ => cur,
        };
        Expr lane1 = cur switch
        {
            PackedFloatsExpr p => p.Lane1,
            VectorConstExpr vc => vc.Lane(1),
            _ => new FloatExpr(0, true),
        };
        if (lane == 0) lane0 = val;
        else if (lane == 1) lane1 = val;
        SetReg(key, new PackedFloatsExpr(lane0, lane1, _f.Single));
    }

    private bool TryEmitPackedSmallStruct(EmitContext ctx, Expr structVal, TypeSignature targetIntType)
    {
        if (structVal.Type is not { } structType) return false;
        var td = _mem.TypeDefOf(structType);
        if (td < 0 || _mem.ValueSize(structType) > 8) return false;
        var fields = _mem.FieldsOf(td, structType).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return false;
        Expr srcExpr = structVal;
        if (srcExpr is not LocalExpr)
        {
            var tmp = NewLocal(structType);
            Expr.EmitAs(ctx, structVal, structType);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            srcExpr = new LocalExpr(tmp);
        }
        Expr? packed = null;
        foreach (var f in fields)
        {
            var ft = _mem.FieldType(f, structType);
            var fsz = Math.Max(1, _mem.ValueSize(ft));
            if (_mem.StructField(srcExpr, td, f.Offset, desiredSize: fsz) is not { } fe)
                return false;
            Expr part = fe.Kind == ValueKind.I8 ? fe : new ConvExpr(fe, _f.Int64);
            if (fsz < 8)
            {
                var mask = (1L << (fsz * 8)) - 1L;
                part = new BinaryExpr(CilOpCodes.And, part, new ConstExpr(mask, ValueKind.I8), ValueKind.I8);
            }
            if (f.Offset > 0)
                part = new BinaryExpr(CilOpCodes.Shl, part, new ConstExpr((int)(f.Offset * 8), ValueKind.I4), ValueKind.I8);
            packed = packed is null ? part : new BinaryExpr(CilOpCodes.Or, packed, part, ValueKind.I8);
        }
        if (packed is null) return false;
        Expr.EmitAs(ctx, packed, targetIntType);
        return true;
    }

    private bool TryEmitUnpackedSmallStruct(EmitContext ctx, TypeSignature structType, Expr packedVal)
    {
        var td = _mem.TypeDefOf(structType);
        if (td < 0 || _mem.ValueSize(structType) > 8) return false;
        var fields = _mem.FieldsOf(td, structType).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return false;
        var packedLocal = packedVal is LocalExpr ple && ple.Local.VariableType.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8
            ? ple
            : null;
        if (packedLocal is null)
        {
            var tmp = NewLocal(_f.Int64);
            Expr.EmitAs(ctx, packedVal, _f.Int64);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            packedLocal = new LocalExpr(tmp);
        }
        var dst = NewLocal(structType);
        var dstExpr = new LocalExpr(dst);
        foreach (var f in fields)
        {
            var ft = _mem.FieldType(f, structType);
            var fsz = Math.Max(1, _mem.ValueSize(ft));
            Expr part = packedLocal;
            if (f.Offset > 0)
                part = new BinaryExpr(CilOpCodes.Shr_Un, packedLocal, new ConstExpr((int)(f.Offset * 8), ValueKind.I4), ValueKind.I8);
            var mask = fsz >= 8 ? -1L : (1L << (fsz * 8)) - 1L;
            if (fsz < 8)
                part = new BinaryExpr(CilOpCodes.And, part, new ConstExpr(mask, ValueKind.I8), ValueKind.I8);
            if (_mem.StructField(dstExpr, td, f.Offset) is FieldExpr fe)
            {
                new AddressExpr(fe.Instance).Emit(ctx);
                Expr.EmitAs(ctx, new ConvExpr(part, ft.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8 ? _f.Int64 : _f.Int32), ft);
                ctx.IL.Add(CilOpCodes.Stfld, fe.Field);
            }
        }
        ctx.IL.Add(CilOpCodes.Ldloc, dst);
        return true;
    }

    private sealed class RodataTableLookupExpr(Expr index, long[] values, int size, bool isFloat, TypeSignature type, CilMethodBody body) : Expr
    {
        internal override IReadOnlyList<Expr> Children => [index];
        public Expr Index => index;
        public long[] Values => values;
        public int Size => size;
        public bool IsFloat => isFloat;
        public CilMethodBody Body => body;
        public override TypeSignature Type => type;
        public override ValueKind Kind => isFloat ? (size == 8 ? ValueKind.R8 : ValueKind.R4) : (size == 8 ? ValueKind.I8 : ValueKind.I4);

        public override void Emit(EmitContext ctx)
        {
            var il = ctx.IL;
            var res = new CilLocalVariable(type);
            body.LocalVariables.Add(res);
            var defLabel = new CilInstructionLabel();
            var endLabel = new CilInstructionLabel();
            var caseLabels = new CilInstructionLabel[values.Length];
            for (var i = 0; i < values.Length; i++) caseLabels[i] = new CilInstructionLabel();

            EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
            il.Add(CilOpCodes.Switch, caseLabels);
            il.Add(CilOpCodes.Br, defLabel);

            for (var i = 0; i < values.Length; i++)
            {
                caseLabels[i].Instruction = il.Add(CilOpCodes.Nop);
                if (isFloat)
                {
                    if (size == 8) il.Add(CilOpCodes.Ldc_R8, BitConverter.Int64BitsToDouble(values[i]));
                    else il.Add(CilOpCodes.Ldc_R4, BitConverter.Int32BitsToSingle(unchecked((int)values[i])));
                }
                else if (size == 8) il.Add(CilOpCodes.Ldc_I8, values[i]);
                else il.Add(CilOpCodes.Ldc_I4, unchecked((int)values[i]));
                il.Add(CilOpCodes.Stloc, res);
                il.Add(CilOpCodes.Br, endLabel);
            }
            defLabel.Instruction = il.Add(CilOpCodes.Nop);
            if (isFloat)
            {
                if (size == 8) il.Add(CilOpCodes.Ldc_R8, 0d);
                else il.Add(CilOpCodes.Ldc_R4, 0f);
            }
            else if (size == 8) il.Add(CilOpCodes.Ldc_I8, 0L);
            else il.Add(CilOpCodes.Ldc_I4_0);
            il.Add(CilOpCodes.Stloc, res);
            endLabel.Instruction = il.Add(CilOpCodes.Nop);
            il.Add(CilOpCodes.Ldloc, res);
        }
    }

}
