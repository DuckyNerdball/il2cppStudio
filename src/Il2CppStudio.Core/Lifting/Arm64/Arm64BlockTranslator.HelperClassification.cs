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
    private Arm64HelperKind ClassifyNativeHelper(ulong va) =>
        ClassifyNativeHelper(_sym.Registration.Reader, _helperCache, va, _symbolNames);

    internal static Arm64HelperKind ClassifyNativeHelper(
        Binary.VirtualReader reader,
        ConcurrentDictionary<ulong, Arm64HelperKind> cache,
        ulong va,
        IReadOnlyDictionary<ulong, string>? symbolNames = null)
    {
        if (cache.TryGetValue(va, out var cached)) return cached;
        var kind = InspectHelper(reader, va, depth: 0, symbolNames);
        cache[va] = kind;
        return kind;
    }

    private static bool IsKnownNoReturnSymbol(string name) =>
        name is "__cxa_throw" or "__cxa_rethrow" or "il2cpp_raise_exception" or "abort" or "_Unwind_Resume"
            or "__stack_chk_fail"
        || name.Contains("il2cpp_codegen_raise_", StringComparison.Ordinal)
        || name.Contains("raise_exception", StringComparison.Ordinal);

    private static bool IsFunctionPrologueAfterCall(in Arm64Instruction ins) =>
        ins.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
        || (ins.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP
            && ins.OperandCount >= 2
            && ins.GetOperand(ins.OperandCount - 1) is { Kind: Arm64OperandKind.Memory } mop
            && ((Arm64MemoryOperand)mop).Accessor is { BaseRegister.Kind: Arm64RegisterKind.SP, IsPreIncrement: true })
        || (ins.Mnemonic == Arm64Mnemonic.SUB && ins.OperandCount >= 3
            && ins.GetOperand(0) is { Kind: Arm64OperandKind.Register } op0 && ((Arm64RegisterOperand)op0).Value.Kind == Arm64RegisterKind.SP
            && ins.GetOperand(1) is { Kind: Arm64OperandKind.Register } op1 && ((Arm64RegisterOperand)op1).Value.Kind == Arm64RegisterKind.SP);

    private static Arm64HelperKind InspectHelper(
        Binary.VirtualReader reader, ulong va, int depth, IReadOnlyDictionary<ulong, string>? symbolNames)
    {
        if (symbolNames is not null && symbolNames.TryGetValue(va, out var directName) && IsKnownNoReturnSymbol(directName))
            return Arm64HelperKind.NoReturn;
        var impl = FollowBThunks(reader, va);
        if (symbolNames is not null && symbolNames.TryGetValue(impl, out var implName))
        {
            if (IsKnownNoReturnSymbol(implName)) return Arm64HelperKind.NoReturn;
            if (implName.Contains("wbarrier", StringComparison.OrdinalIgnoreCase)) return Arm64HelperKind.WriteBarrier;
            if (implName.Contains("runtime_class_init", StringComparison.OrdinalIgnoreCase)) return Arm64HelperKind.ClassInit;
            if (implName == "il2cpp_object_new") return Arm64HelperKind.ObjectNew;
            if (implName == "il2cpp_object_unbox") return Arm64HelperKind.Unbox;
        }
        var scanVa = impl;
        var unboxProbe = reader.Slice(impl, 24);
        if (unboxProbe.Length >= 8)
        {
            var probeIdx = 0;
            Arm64Instruction? firstOp = null;
            for (var off = 0; off + 4 <= unboxProbe.Length; off += 4)
            {
                var pIns = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(unboxProbe.Slice(off, 4)));
                if (pIns.Id == Arm64InstructionId.Invalid) break;
                if (pIns.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
                if (probeIdx == 0) { firstOp = pIns; probeIdx++; continue; }
                if (probeIdx == 1 && firstOp is { Mnemonic: Arm64Mnemonic.ADD, OperandCount: >= 3 } a0
                    && a0.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)a0.GetOperand(0)).Value is { Kind: Arm64RegisterKind.X, Index: 0 }
                    && a0.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)a0.GetOperand(1)).Value is { Kind: Arm64RegisterKind.X, Index: 0 }
                    && a0.GetOperand(2).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)a0.GetOperand(2)).Value == 16
                    && pIns.Mnemonic == Arm64Mnemonic.RET)
                    return Arm64HelperKind.Unbox;
                break;
            }
        }
        if (depth == 0 && !EnvSwitches.IsOn(EnvSwitches.NoArm64GuardHelpers))
        {
            var guardBody = DecodeGuardBody(reader, impl);
            if (NullCheckShape(guardBody)) return Arm64HelperKind.NullCheck;
            if (ArrayStoreCheckShape(guardBody)) return Arm64HelperKind.ArrayCheck;
            if (ArrayElementStoreShape(guardBody)) return Arm64HelperKind.ArrayElementStore;
            if (AtomicExchangeRefShape(guardBody)) return Arm64HelperKind.AtomicExchangeRef;
        }
        var head = reader.Slice(scanVa, 160);
        if (head.Length >= 8)
        {
            var sawBl = false;
            var sawRet = false;
            var sawBr = false;
            var sawCond = false;
            var sawExternalB = false;
            var scanBytes = 0;
            List<ulong>? blTargets = depth < 3 ? [] : null;
            for (var off = 0; off + 4 <= head.Length; off += 4)
            {
                var raw = BinaryPrimitives.ReadUInt32LittleEndian(head.Slice(off, 4));
                if (raw == 0) break;
                var ins = Arm64Instruction.Decode(raw);
                if (ins.Id == Arm64InstructionId.Invalid) break;
                var m = ins.Mnemonic;
                if (sawBl && IsFunctionPrologueAfterCall(ins))
                    break;
                scanBytes = off + 4;
                if (m is Arm64Mnemonic.RET or Arm64Mnemonic.BR)
                {
                    if (m == Arm64Mnemonic.RET) sawRet = true;
                    else sawBr = true;
                    break;
                }
                if (m == Arm64Mnemonic.B && ins.OperandCount == 1)
                {
                    var bTarget = Arm64Lifter.BranchTarget(scanVa + (ulong)off, ins, 0);
                    if (bTarget < scanVa || bTarget >= scanVa + 160)
                    {
                        if (sawBl && !sawCond && blTargets is not null)
                            blTargets.Add(bTarget);
                        else
                            sawExternalB = true;
                        break;
                    }
                }
                if (m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    || (m == Arm64Mnemonic.B && ins.OperandCount == 2))
                {
                    sawCond = true;
                }
                else if (m == Arm64Mnemonic.BL)
                {
                    sawBl = true;
                    if (blTargets is not null)
                    {
                        var target = Arm64Lifter.BranchTarget(scanVa + (ulong)off, ins, 0);
                        if (target != scanVa && target != va) blTargets.Add(target);
                    }
                }
                else if (sawBl && m is Arm64Mnemonic.UDF or Arm64Mnemonic.BRK)
                {
                    return Arm64HelperKind.NoReturn;
                }
            }
            if (sawBl && !sawRet && !sawBr && !sawExternalB)
            {
                if (!sawCond && scanBytes <= 16) return Arm64HelperKind.NoReturn;
                if (blTargets is not null)
                {
                    foreach (var target in blTargets)
                    {
                        if (InspectHelper(reader, target, depth + 1, symbolNames) == Arm64HelperKind.NoReturn)
                            return Arm64HelperKind.NoReturn;
                    }
                }
            }
        }
        if (depth > 0) return Arm64HelperKind.Unknown;

        var body = reader.Slice(impl, 224);
        if (body.Length < 8) return Arm64HelperKind.Unknown;

        var hasAtomicLoad = false;
        var hasAtomicStore = false;
        var hasCall = false;
        var hasBitMask = false;
        var hasMetadataTagDecode = false;
        var ubfxFromArgCount = 0;
        var lsrFromArgCount = 0;
        var checksCctorFlag = false;
        var storesKlassPtr = false;
        var storesKlassPostInc = false;
        var loadsInstanceSize = false;
        var loadsZeroOffset = false;
        var loadsElemClassToX1 = false;
        var cbzCount = 0;
        var hasRetInBody = false;

        var preRetInsns = 0;
        var fsubSingle = 0;
        var fmulSingle = 0;
        var faddSingle = 0;
        var fmaddSingle = 0;
        var hasFsqrtSingle = false;
        var hasFcvtStoD = false;
        var hasFcmp = false;
        var fcvtzsCount = 0;
        var hasTst1 = false;
        var hasFcsel = false;
        var hasFrintm = false;
        var stoppedByPrologue = false;

        for (var off = 0; off + 4 <= body.Length; off += 4)
        {
            var raw = BinaryPrimitives.ReadUInt32LittleEndian(body.Slice(off, 4));
            if (raw == 0) break;
            var ins = Arm64Instruction.Decode(raw);
            if (ins.Id == Arm64InstructionId.Invalid) break;
            if (hasRetInBody && !stoppedByPrologue && IsFunctionPrologueAfterCall(ins))
                stoppedByPrologue = true;
            if (!stoppedByPrologue)
            {
                if (!hasRetInBody)
                    preRetInsns++;
                switch (ins.Mnemonic)
                {
                    case Arm64Mnemonic.FRINTM:
                        hasFrintm = true; break;
                }
            }
            if (!hasRetInBody)
            {
                switch (ins.Mnemonic)
                {
                    case Arm64Mnemonic.FSUB when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fsubSingle++; break;
                    case Arm64Mnemonic.FMUL when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fmulSingle++; break;
                    case Arm64Mnemonic.FADD when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        faddSingle++; break;
                    case Arm64Mnemonic.FMADD when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fmaddSingle++; break;
                    case Arm64Mnemonic.FSQRT when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        hasFsqrtSingle = true; break;
                    case Arm64Mnemonic.FCVT when ins.OperandCount >= 2
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.D
                        && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(1)).Value.VKind == Arm64RegisterVKind.S:
                        hasFcvtStoD = true; break;
                    case Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE:
                        hasFcmp = true; break;
                    case Arm64Mnemonic.FCVTZS:
                        fcvtzsCount++; break;
                    case Arm64Mnemonic.TST when ins.OperandCount >= 2
                        && ins.GetOperand(1).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)ins.GetOperand(1)).Value == 1:
                        hasTst1 = true; break;
                    case Arm64Mnemonic.ANDS when ins.OperandCount >= 3
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(0)).IsZeroRegister
                        && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)ins.GetOperand(2)).Value == 1:
                        hasTst1 = true; break;
                    case Arm64Mnemonic.FCSEL:
                        hasFcsel = true; break;
                }
            }
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.LDXR or Arm64Mnemonic.LDAXR: hasAtomicLoad = true; break;
                case Arm64Mnemonic.STXR or Arm64Mnemonic.STLXR: hasAtomicStore = true; break;
                case Arm64Mnemonic.UBFX:
                    hasBitMask = true;
                    if (ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                        && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0)
                    {
                        ubfxFromArgCount++;
                        if (ins.OperandCount >= 4
                            && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                            && ins.GetOperand(3).Kind == Arm64OperandKind.Immediate)
                        {
                            var lsb = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                            var width = ((Arm64ImmediateOperand)ins.GetOperand(3)).Value;
                            if ((lsb == 29 && width == 3) || (lsb == 1 && width == 28))
                                hasMetadataTagDecode = true;
                        }
                    }
                    break;
                case Arm64Mnemonic.LSR:
                    hasBitMask = true;
                    if (ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                        && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0)
                        lsrFromArgCount++;
                    break;
                case Arm64Mnemonic.ORR: hasBitMask = true; break;
                case Arm64Mnemonic.BL or Arm64Mnemonic.BLR: hasCall = true; break;
                case Arm64Mnemonic.CBZ: cbzCount++; break;
                case Arm64Mnemonic.RET: hasRetInBody = true; break;
                case Arm64Mnemonic.LDR when ins.OperandCount >= 2 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Memory:
                    var ldrAcc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
                    if (ldrAcc.BaseRegister.Kind != Arm64RegisterKind.SP)
                    {
                        if (ldrAcc.Immediate == 0) loadsZeroOffset = true;
                        else if (ldrAcc.Immediate == 64 && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 1)
                            loadsElemClassToX1 = true;
                    }
                    break;
                case Arm64Mnemonic.LDRB when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.Immediate == 303:
                    checksCctorFlag = true; break;
                case Arm64Mnemonic.STP when ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(2)).Accessor is { BaseRegister.Index: 0, Immediate: 0 }
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(1)).IsZeroRegister:
                    storesKlassPtr = true; break;
                case Arm64Mnemonic.STR when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { BaseRegister.Index: 0, Immediate: 0 }:
                    storesKlassPtr = true; break;
                // Allocation variant: descriptor stored at the fresh object
                // header with post-increment past it (str xKlass, [xObj], #16).
                case Arm64Mnemonic.STR when ins.OperandCount >= 3 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.BaseRegister.Kind == Arm64RegisterKind.X
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && !((Arm64RegisterOperand)ins.GetOperand(0)).IsZeroRegister
                    && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                    && ((Arm64ImmediateOperand)ins.GetOperand(2)).Value == 16:
                    storesKlassPostInc = true; break;
                case Arm64Mnemonic.LDRSW when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { BaseRegister.Kind: Arm64RegisterKind.X } sizeAcc
                    && sizeAcc.Immediate is >= 0x80 and <= 0x140:
                    loadsInstanceSize = true; break;
            }
        }

        if (hasRetInBody && !storesKlassPtr && !hasCall && preRetInsns <= 6
            && IsCompactArm64ClassInitStub(body))
            return Arm64HelperKind.ClassInit;
        if (hasMetadataTagDecode)
            return Arm64HelperKind.ClassInit;
        if (hasAtomicLoad && hasAtomicStore && hasBitMask && !hasCall)
            return Arm64HelperKind.WriteBarrier;
        // MSVC Windows ARM64 & Unity 6000 Android ARM64 card-table mark (il2cpp_gc_wbarrier_generic_internal): ubfx/lsr slices on x0.
        if ((ubfxFromArgCount >= 2 || (ubfxFromArgCount >= 1 && lsrFromArgCount >= 1)) && hasBitMask && !checksCctorFlag && !storesKlassPtr)
            return Arm64HelperKind.WriteBarrier;
        if (loadsZeroOffset && loadsElemClassToX1 && cbzCount >= 2 && hasCall && hasRetInBody && !checksCctorFlag && !storesKlassPtr)
            return Arm64HelperKind.ArrayCheck;
        if (checksCctorFlag && hasAtomicLoad)
            return Arm64HelperKind.ClassInit;
        if (storesKlassPtr && hasCall && !checksCctorFlag)
            return Arm64HelperKind.ObjectNew;
        if (storesKlassPostInc && loadsInstanceSize && hasCall && hasRetInBody && !checksCctorFlag)
            return Arm64HelperKind.ObjectNew;
        if (hasRetInBody && !storesKlassPtr && !checksCctorFlag && !hasAtomicLoad && !hasMetadataTagDecode
            && preRetInsns <= 48 && fsubSingle == 3 && fmulSingle + fmaddSingle == 3 && faddSingle + fmaddSingle == 2 && hasFsqrtSingle)
            return Arm64HelperKind.Vector3Distance;
        if (hasRetInBody && hasCall && hasFcvtStoD && hasFcmp && fcvtzsCount >= 2 && hasTst1 && hasFcsel && hasFrintm
            && !storesKlassPtr && !checksCctorFlag)
            return Arm64HelperKind.MathfRoundToInt;
        return Arm64HelperKind.Unknown;
    }

    /// <summary>
    /// The class-initialisation implementation's fast path, exactly:
    /// load the initialisation flag from the descriptor argument
    /// (x0) at a flag offset, test it against zero, and return
    /// before any call when it is set; the cold path behind the
    /// return contains a call. A flag load from any other register
    /// or offset, a call before the return, or no cold call at all
    /// declines — that body is some other helper that happens to
    /// read a field.
    /// </summary>
    internal static bool IsClassInitImplShape(Binary.VirtualReader reader, ulong impl)
    {
        var body = reader.Slice(impl, 224);
        var flagReg = -1;
        var tested = false;
        var returned = false;
        for (var off = 0; off + 4 <= body.Length; off += 4)
        {
            var ins = Arm64Instruction.Decode(
                BinaryPrimitives.ReadUInt32LittleEndian(body.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) return false;
            if (!returned)
            {
                if (off > 64) return false;
                switch (ins.Mnemonic)
                {
                    case Arm64Mnemonic.BL or Arm64Mnemonic.BLR:
                        return false;
                    case Arm64Mnemonic.LDR when ins.OperandCount >= 2
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.Kind == Arm64RegisterKind.W
                        && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                        && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is
                            { BaseRegister.Kind: Arm64RegisterKind.X, BaseRegister.Index: 0 } acc
                        && IsInitFlagLoad(acc.Immediate, 4):
                        flagReg = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
                        break;
                    case Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ when flagReg >= 0
                        && ins.OperandCount >= 1
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == flagReg:
                        tested = true;
                        break;
                    case Arm64Mnemonic.RET:
                        if (!tested) return false;
                        returned = true;
                        break;
                }
            }
            else if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                return true;
        }
        return false;
    }

    internal static bool IsCompactArm64ClassInitStub(ReadOnlySpan<byte> body)
    {
        if (body.Length < 16) return false;
        var i0 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[..4]));
        var i1 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[4..8]));
        var i2 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[8..12]));
        var i3 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[12..16]));
        if (i0.Id == Arm64InstructionId.Invalid || i1.Id == Arm64InstructionId.Invalid
            || i2.Id == Arm64InstructionId.Invalid || i3.Id == Arm64InstructionId.Invalid)
            return false;
        if (i0.Mnemonic != Arm64Mnemonic.LDR || i0.OperandCount < 2
            || i0.GetOperand(0).Kind != Arm64OperandKind.Register
            || ((Arm64RegisterOperand)i0.GetOperand(0)).Value.Kind != Arm64RegisterKind.W
            || i0.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var acc = ((Arm64MemoryOperand)i0.GetOperand(1)).Accessor;
        if (acc.BaseRegister.Kind != Arm64RegisterKind.X || acc.BaseRegister.Index != 0)
            return false;
        if (acc.Immediate is not (0xD8 or 0xDC or 0xE0 or 0xE4 or 0x12C or 0x12F or 0x130 or 0x134))
            return false;
        return i1.Mnemonic == Arm64Mnemonic.CBNZ
            && i2.Mnemonic == Arm64Mnemonic.B
            && i3.Mnemonic == Arm64Mnemonic.RET;
    }

    // ---- guard-helper exact body shapes ---------------------------------
    //
    // Three out-of-line runtime guards whose whole body is the proof.
    // Each matcher is an exact instruction sequence (optional link
    // register save/restore, register choice for the descriptor load,
    // and the two store/barrier argument orders are the only freedoms);
    // any other instruction declines. The cold leg must end in a call
    // with no return path after it in the shape: a call that returned
    // would fall into whatever follows the helper, so the cold leg is
    // noreturn by construction, and an epilogue after it declines.

    private static List<Arm64Insn> DecodeGuardBody(Binary.VirtualReader reader, ulong va)
    {
        var list = new List<Arm64Insn>();
        var bytes = reader.Slice(va, 96);
        for (var off = 0; off + 4 <= bytes.Length; off += 4)
        {
            var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) break;
            if (ins.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
                or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
            list.Add(new Arm64Insn(va + (ulong)off, ins));
        }
        return list;
    }

    private static int GuardReg(in Arm64Instruction ins, int operand) =>
        ins.OperandCount > operand && ins.GetOperand(operand).Kind == Arm64OperandKind.Register
            ? Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(operand)) : -2;

    private static bool GuardMem(in Arm64Instruction ins, int operand, int baseReg, long immediate) =>
        ins.OperandCount > operand && ins.GetOperand(operand).Kind == Arm64OperandKind.Memory
        && ((Arm64MemoryOperand)ins.GetOperand(operand)).Accessor is { } acc
        && !acc.HasIndexRegister && !acc.IsPreIncrement
        && Arm64Lifter.RawRegKey(acc.BaseRegister) == baseReg && acc.Immediate == immediate;

    private static bool IsLinkSave(in Arm64Instruction ins) =>
        ins.Mnemonic == Arm64Mnemonic.STR && GuardReg(ins, 0) == 30
        && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
        && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is
            { BaseRegister.Kind: Arm64RegisterKind.SP, IsPreIncrement: true, Immediate: -16 };

    private static bool IsLinkRestore(in Arm64Instruction ins) =>
        ins.Mnemonic == Arm64Mnemonic.LDR && GuardReg(ins, 0) == 30
        && GuardMem(ins, 1, 99, 0)
        && ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
        && ((Arm64ImmediateOperand)ins.GetOperand(2)).Value == 16;

    private static bool IsMovReg(in Arm64Instruction ins, int dst, int src) =>
        ins.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.ORR
        && GuardReg(ins, 0) == dst && GuardReg(ins, 1) == src
        && (ins.OperandCount < 3 || GuardReg(ins, 2) == -1);

    // cbz x0, cold; ret; cold: str x30, [sp, #-16]!; bl throw
    // The value is only tested against zero; the fast path returns it
    // untouched and the cold path never returns.
    internal static bool NullCheckShape(IReadOnlyList<Arm64Insn> insns)
    {
        if (insns.Count < 4) return false;
        var (a0, i0) = insns[0];
        if (i0.Mnemonic != Arm64Mnemonic.CBZ || GuardReg(i0, 0) != 0) return false;
        if (Arm64Lifter.BranchTarget(a0, i0, 1) != insns[2].Address) return false;
        if (insns[1].Ins.Mnemonic != Arm64Mnemonic.RET) return false;
        if (!IsLinkSave(insns[2].Ins)) return false;
        if (insns[3].Ins.Mnemonic != Arm64Mnemonic.BL) return false;
        // A return path after the cold call would make it a plain
        // conditional call, not a guard: decline.
        return insns.Count < 5
            || (insns[4].Ins.Mnemonic != Arm64Mnemonic.RET && !IsLinkRestore(insns[4].Ins));
    }

    // [str x30, [sp, #-16]!]; cbz x1, done; ldr xK, [x0];
    // mov x0, x1; ldr xM, [xK, #64]; [mov x1, xM]; bl isinst;
    // cbz x0, cold; done: [ldr x30, [sp], #16]; ret;
    // cold: bl factory; mov x1, xzr; bl raise
    // x0 is the array, x1 the value: a null value passes, otherwise
    // the value must be an instance of the array descriptor's element
    // descriptor (offset 64) or the cold leg throws. That is exactly
    // the covariance check a reference element store performs.
    internal static bool ArrayStoreCheckShape(IReadOnlyList<Arm64Insn> insns)
    {
        var i = 0;
        if (i < insns.Count && IsLinkSave(insns[i].Ins)) i++;
        if (insns.Count < i + 8) return false;
        var cbz = insns[i];
        if (cbz.Ins.Mnemonic != Arm64Mnemonic.CBZ || GuardReg(cbz.Ins, 0) != 1) return false;
        var done = Arm64Lifter.BranchTarget(cbz.Address, cbz.Ins, 1);
        var klassLoad = insns[i + 1].Ins;
        if (klassLoad.Mnemonic != Arm64Mnemonic.LDR || !GuardMem(klassLoad, 1, 0, 0)) return false;
        var klassReg = GuardReg(klassLoad, 0);
        if (klassReg < 2) return false;
        if (!IsMovReg(insns[i + 2].Ins, 0, 1)) return false;
        var elemLoad = insns[i + 3].Ins;
        if (elemLoad.Mnemonic != Arm64Mnemonic.LDR || !GuardMem(elemLoad, 1, klassReg, 64)) return false;
        var elemReg = GuardReg(elemLoad, 0);
        var j = i + 4;
        if (elemReg != 1)
        {
            if (j >= insns.Count || !IsMovReg(insns[j].Ins, 1, elemReg)) return false;
            j++;
        }
        if (insns.Count < j + 4) return false;
        if (insns[j].Ins.Mnemonic != Arm64Mnemonic.BL) return false;
        var resultTest = insns[j + 1];
        if (resultTest.Ins.Mnemonic != Arm64Mnemonic.CBZ || GuardReg(resultTest.Ins, 0) != 0) return false;
        var cold = Arm64Lifter.BranchTarget(resultTest.Address, resultTest.Ins, 1);
        var k = j + 2;
        if (insns[k].Address != done) return false;
        if (IsLinkRestore(insns[k].Ins)) k++;
        if (k >= insns.Count || insns[k].Ins.Mnemonic != Arm64Mnemonic.RET) return false;
        k++;
        if (k >= insns.Count || insns[k].Address != cold) return false;
        // Cold leg: at least one call and no return in the shape.
        var coldCall = false;
        for (; k < insns.Count && k < j + 8; k++)
        {
            if (insns[k].Ins.Mnemonic == Arm64Mnemonic.BL) coldCall = true;
            if (insns[k].Ins.Mnemonic == Arm64Mnemonic.RET) return false;
        }
        return coldCall;
    }

    // [str x30, [sp, #-16]!]; ldr wK, [x0, #24]; cmp w1, wK;
    // b.hs cold; add x0, x0, x1, lsl #3;
    // (str x2, [x0, #32]!; mov x1, x2 | mov x1, x2; str x2, [x0, #32]!);
    // b barrier; cold: [str x30, [sp, #-16]!]; bl throw
    // Bounds-checked reference element store: length at +24, elements
    // at +32 with 8-byte stride, then the write barrier tail call
    // with (element address, value). Exactly a reference stelem.
    internal static bool ArrayElementStoreShape(IReadOnlyList<Arm64Insn> insns)
    {
        var i = 0;
        if (i < insns.Count && IsLinkSave(insns[i].Ins)) i++;
        if (insns.Count < i + 8) return false;
        var lengthLoad = insns[i].Ins;
        if (lengthLoad.Mnemonic != Arm64Mnemonic.LDR || !GuardMem(lengthLoad, 1, 0, 24)) return false;
        var lengthReg = GuardReg(lengthLoad, 0);
        if (lengthReg < 2) return false;
        var cmp = insns[i + 1].Ins;
        if (cmp.Mnemonic is not (Arm64Mnemonic.CMP or Arm64Mnemonic.SUBS)
            || GuardReg(cmp, 0) is not (-1 or 31) && cmp.Mnemonic == Arm64Mnemonic.SUBS
            || GuardReg(cmp, cmp.Mnemonic == Arm64Mnemonic.CMP ? 0 : 1) != 1
            || GuardReg(cmp, cmp.Mnemonic == Arm64Mnemonic.CMP ? 1 : 2) != lengthReg)
            return false;
        var bounds = insns[i + 2];
        if (bounds.Ins.Mnemonic != Arm64Mnemonic.B || bounds.Ins.OperandCount != 2) return false;
        // b.hs (unsigned above-or-same): index >= length.
        if (((Arm64EnumOperand)bounds.Ins.GetOperand(0)).AsConditional
            != Arm64ConditionalKind.HS) return false;
        var cold = Arm64Lifter.BranchTarget(bounds.Address, bounds.Ins, 1);
        var address = insns[i + 3].Ins;
        if (address.Mnemonic != Arm64Mnemonic.ADD || GuardReg(address, 0) != 0
            || GuardReg(address, 1) != 0 || GuardReg(address, 2) != 1
            || address.OperandCount < 4
            || address.GetOperand(3).Kind != Arm64OperandKind.Shift
            || ((Arm64ShiftOperand)address.GetOperand(3)).Amount != 3) return false;
        // str x2, [x0, #32]! — pre-indexed element address writeback.
        bool IsStore(in Arm64Instruction ins) =>
            ins.Mnemonic == Arm64Mnemonic.STR && GuardReg(ins, 0) == 2
            && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
            && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { } storeAcc
            && !storeAcc.HasIndexRegister && storeAcc.IsPreIncrement
            && Arm64Lifter.RawRegKey(storeAcc.BaseRegister) == 0
            && storeAcc.Immediate == 32;
        var first = insns[i + 4].Ins;
        var second = insns[i + 5].Ins;
        if (!((IsStore(first) && IsMovReg(second, 1, 2))
                || (IsMovReg(first, 1, 2) && IsStore(second))))
            return false;
        var tailIndex = i + 6;
        if (tailIndex < insns.Count && IsLinkRestore(insns[tailIndex].Ins)) tailIndex++;
        if (tailIndex >= insns.Count) return false;
        var tail = insns[tailIndex].Ins;
        if (tail.Mnemonic != Arm64Mnemonic.B || tail.OperandCount != 1) return false;
        var k = tailIndex + 1;
        if (k >= insns.Count || insns[k].Address != cold) return false;
        if (insns[k].Ins.Mnemonic == Arm64Mnemonic.BL) return true;
        return IsLinkSave(insns[k].Ins) && k + 1 < insns.Count
            && insns[k + 1].Ins.Mnemonic == Arm64Mnemonic.BL;
    }

    // stp x30, x19, [sp, #-16]!; loop: ldaxr x19, [x0];
    // stlxr w8, x1, [x0]; cbnz w8, loop; dmb ish; bl barrier;
    // mov x0, x19; ldp x30, x19, [sp], #16; ret
    // Load-acquire/store-release exchange of the pointer at x0 with
    // x1, returning the old pointer, then the write barrier on the
    // place. Exactly a reference Interlocked.Exchange.
    internal static bool AtomicExchangeRefShape(IReadOnlyList<Arm64Insn> insns)
    {
        if (insns.Count < 9) return false;
        var prologue = insns[0].Ins;
        if (prologue.Mnemonic != Arm64Mnemonic.STP || GuardReg(prologue, 0) != 30
            || GuardReg(prologue, 1) != 19 || prologue.OperandCount < 3
            || prologue.GetOperand(2).Kind != Arm64OperandKind.Memory
            || ((Arm64MemoryOperand)prologue.GetOperand(2)).Accessor is not
                { BaseRegister.Kind: Arm64RegisterKind.SP, IsPreIncrement: true, Immediate: -16 })
            return false;
        var load = insns[1].Ins;
        if (load.Mnemonic != Arm64Mnemonic.LDAXR || GuardReg(load, 0) != 19
            || !GuardMem(load, 1, 0, 0)) return false;
        var store = insns[2].Ins;
        if (store.Mnemonic != Arm64Mnemonic.STLXR || GuardReg(store, 0) != 8
            || GuardReg(store, 1) != 1 || !GuardMem(store, 2, 0, 0)) return false;
        var retry = insns[3];
        if (retry.Ins.Mnemonic != Arm64Mnemonic.CBNZ || GuardReg(retry.Ins, 0) != 8
            || Arm64Lifter.BranchTarget(retry.Address, retry.Ins, 1) != insns[1].Address)
            return false;
        if (insns[4].Ins.Mnemonic != Arm64Mnemonic.DMB) return false;
        if (insns[5].Ins.Mnemonic != Arm64Mnemonic.BL) return false;
        if (!IsMovReg(insns[6].Ins, 0, 19)) return false;
        var epilogue = insns[7].Ins;
        if (epilogue.Mnemonic != Arm64Mnemonic.LDP || GuardReg(epilogue, 0) != 30
            || GuardReg(epilogue, 1) != 19) return false;
        return insns[8].Ins.Mnemonic == Arm64Mnemonic.RET;
    }

    internal static string HeadShape(Binary.VirtualReader reader, ulong va)
    {
        var s = reader.Slice(va, 24);
        var parts = new List<string>();
        for (var off = 0; off + 4 <= s.Length && parts.Count < 4; off += 4)
        {
            var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(s.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) { parts.Add("invalid"); break; }
            var m = ins.Mnemonic;
            if (m is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
            if (m == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 0
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate)
                parts.Add($"addx0#{((Arm64ImmediateOperand)ins.GetOperand(2)).Value}");
            else if (m == Arm64Mnemonic.B && ins.OperandCount == 1) { parts.Add("b"); break; }
            else if (m == Arm64Mnemonic.BR) { parts.Add("br"); break; }
            else if (m == Arm64Mnemonic.RET) { parts.Add("ret"); break; }
            else parts.Add(m.ToString().ToLowerInvariant());
        }
        return parts.Count == 0 ? "empty" : string.Join("+", parts);
    }

    private static int FindStaticMethodIndex(MetadataModel md, string typeFullName, string methodName, int paramCount)
    {
        foreach (var t in md.Types)
        {
            if (t.FullName != typeFullName) continue;
            foreach (var m in t.Methods)
                if (m.Name == methodName && m.ParameterTypeIndices.Count == paramCount)
                    return m.Index;
        }
        return -1;
    }

    private static ulong FollowBThunks(Binary.VirtualReader reader, ulong va)
    {
        for (var hop = 0; hop < 4; hop++)
        {
            var s = reader.Slice(va, 20);
            if (s.Length < 4) break;
            var followed = false;
            for (var off = 0; off + 4 <= Math.Min(16, s.Length); off += 4)
            {
                var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(s.Slice(off, 4)));
                if (ins.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.BTI or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
                if (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Label)
                {
                    va = Arm64Lifter.BranchTarget(va + (ulong)off, ins, 0);
                    followed = true;
                }
                break;
            }
            if (!followed) break;
        }
        return va;
    }

    private Expr? BuildArm64Math(string name)
    {
        if (!Runtime.CrtMath.IsKnown(name)) return null;
        var args = Runtime.CrtMath.ArgCount(name);
        var single = name.EndsWith('f');
        var list = new Expr[args];
        for (var i = 0; i < args; i++) list[i] = single ? new ConvExpr(GetRegRaw(32 + i), _f.Double) : GetRegRaw(32 + i);
        var call = Runtime.CrtMath.BuildFromDoubleArgs(name, list, _f);
        return call is null ? null : single ? new ConvExpr(call, _f.Single) : call;
    }

}
