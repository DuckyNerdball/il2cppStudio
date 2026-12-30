using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Recovered inlined class-hierarchy <c>isinst</c> branch replacing a raw depth/hierarchy check.</summary>
public sealed record TypeTestBranch(Register Object, int CaptureIndex, MetadataUsage Target, bool BranchOnSuccess);

/// <summary>Recovered inlined class-hierarchy <c>isinst</c> cmov diamond producing a typed reference directly.</summary>
public sealed record TypeTestResult(Register Destination, Register Object, int CaptureIndex, MetadataUsage Target);

/// <summary>Recovered inlined class-hierarchy <c>castclass</c> guard whose failure path is a proven trap.</summary>
public sealed record TypeTestCast(Register Object, int CaptureIndex, MetadataUsage Target);

/// <summary>
/// Recovers inlined class-hierarchy <c>isinst</c> and <c>castclass</c> sequences (Win64/SysV and Win32 x86)
/// before runtime-check elision can fold the hierarchy branches to a constant or null.
/// </summary>
internal static class InlinedTypeTestRecovery
{
    internal const ulong DefaultTypeHierarchyDepthOffset = 0x130;
    internal const ulong DefaultTypeHierarchyOffset = 0xC8;
    private const int MaxBackwardSteps = 16;

    internal static int Recover(BlockGraph graph, Func<ulong, MetadataUsage?> tryGetUsage,
        ulong typeHierarchyOffset = DefaultTypeHierarchyOffset,
        ulong typeHierarchyDepthOffset = DefaultTypeHierarchyDepthOffset,
        Func<ulong, bool>? isTrapVa = null)
    {
        if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.SysV or NativeAbi.Win32)) return 0;
        var isWin32 = ArgumentLocations.Abi == NativeAbi.Win32;
        var instructions = graph.Instructions;
        if (instructions.Count < 7) return 0;

        var indexOfVa = new Dictionary<ulong, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++) indexOfVa[instructions[i].IP] = i;

        var incomingBranches = BuildIncomingBranches(instructions, graph.Elided, indexOfVa);
        var factory = new InstructionInfoFactory();
        NativeRegisterZeroProof? zeroProof = null;
        var recovered = 0;

        for (var i0 = 0; i0 + 6 < instructions.Count; i0++)
        {
            if (graph.Elided.Contains(i0)) continue;
            var coreLen = 6;
            var reloadObjReg = Register.None;
            var matched = isWin32
                ? TryMatchWin32Core(instructions, graph.Elided, incomingBranches, i0,
                    typeHierarchyOffset, typeHierarchyDepthOffset,
                    out var targetReg, out var klassReg, out var depthReg, out var idxReg, out var hierReg, out var failTarget,
                    out coreLen, out reloadObjReg)
                : TryMatchCore(instructions, graph.Elided, incomingBranches, i0,
                    typeHierarchyOffset, typeHierarchyDepthOffset,
                    out targetReg, out klassReg, out depthReg, out idxReg, out hierReg, out failTarget);
            if (!matched)
            {
                // Ceiling detail: a depth-byte compare is a type-test candidate
                // even when the surrounding core shape differs.
                if (!isWin32 && instructions[i0] is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt8,
                        MemoryDisplacement64: var depthDisp } && depthDisp == typeHierarchyDepthOffset)
                {
                    ShapeCounters.Hit("type-test-decline:core-shape");
                    if (ShapeCounters.Enabled)
                        ShapeCounters.Hit(CoreShapeDetail(instructions, i0, typeHierarchyOffset, typeHierarchyDepthOffset));
                }
                continue;
            }
            ShapeCounters.Hit("type-test-core-matched");

            var i2 = i0 + 2;
            var resolved = isWin32
                ? TryResolveWin32Sources(instructions, graph.Elided, incomingBranches, factory, tryGetUsage, i0,
                    targetReg, klassReg, out var klassLoadIdx, out var objReg, out var usage)
                : TryResolveSources(instructions, graph.Elided, incomingBranches, factory, tryGetUsage, i0,
                    targetReg, klassReg, out klassLoadIdx, out objReg, out usage);
            if (!resolved)
            {
                ShapeCounters.Hit("type-test-decline:sources");
                continue;
            }

            if (reloadObjReg != Register.None && objReg.GetFullRegister() != reloadObjReg)
                continue;

            // Reject if objReg is overwritten between klass load and the hierarchy core (or reload instruction).
            var checkEnd = reloadObjReg != Register.None ? i0 + 3 : i0;
            if (WritesBetween(instructions, graph.Elided, factory, klassLoadIdx + 1, checkEnd, objReg))
            {
                ShapeCounters.Hit("type-test-decline:obj-overwritten");
                continue;
            }

            var i6 = i0 + coreLen;
            if (i6 >= instructions.Count || graph.Elided.Contains(i6) || HasIncomingBranch(incomingBranches, i6))
            {
                ShapeCounters.Hit("type-test-decline:next-elided-or-target");
                continue;
            }
            var next6 = instructions[i6];

            // Shape A: direct-fail `jne failTarget` matching `jb failTarget`.
            if (next6.Mnemonic == Mnemonic.Jne && next6.NearBranchTarget == failTarget)
            {
                if (!indexOfVa.ContainsKey(failTarget)) continue;

                // Shape A0: failTarget is a proven non-returning trap -> inlined castclass.
                if (isTrapVa?.Invoke(failTarget) == true)
                {
                    var castCaptureIdx = WritesBetween(instructions, graph.Elided, factory, i0, i6, objReg) ? klassLoadIdx : -1;
                    if (castCaptureIdx >= 0) graph.TypeTestCaptures[castCaptureIdx] = objReg;
                    for (var k = i0; k < i6; k++) graph.Elided.Add(k);
                    if (castCaptureIdx < 0 && klassLoadIdx >= 0 && klassLoadIdx < i0
                        && IsDeadAfter(instructions, graph.Elided, indexOfVa, factory, i6 + 1, klassReg,
                            callKillsVolatile: true, maxSteps: 256))
                        graph.Elided.Add(klassLoadIdx);
                    graph.TypeTestCasts[i6] = new TypeTestCast(objReg.GetFullRegister(), castCaptureIdx, usage);
                    ShapeCounters.Hit("type-test-castclass");
                    recovered++;
                    i0 = i6;
                    continue;
                }

                if (isWin32)
                {
                    // Win32 inlined isinst branch (non-trap failure target)
                    var w32CaptureIdx = WritesBetween(instructions, graph.Elided, factory, i0, i6, objReg) ? klassLoadIdx : -1;
                    if (w32CaptureIdx >= 0) graph.TypeTestCaptures[w32CaptureIdx] = objReg;
                    graph.Elided.Add(i2);
                    ElideCoreIfScratchDead(graph, instructions, indexOfVa, factory, i0, coreLen,
                        [depthReg, idxReg, hierReg], [i6 + 1, indexOfVa[failTarget]]);
                    graph.TypeTestBranches[i6] = new TypeTestBranch(objReg.GetFullRegister(), w32CaptureIdx, usage, BranchOnSuccess: false);
                    recovered++;
                    i0 = i6;
                    continue;
                }

                // Shape A2: both successors carry the same flag/cmov tail
                // (success sets the flag, fail clears it), so the whole
                // sequence is one isinst result value, not a branch plus
                // two residue tails.
                if (TryMatchDuplicatedCmovTails(instructions, graph.Elided, incomingBranches, indexOfVa, factory,
                        i0, i6, objReg, depthReg, idxReg, hierReg, targetReg, klassReg,
                        out var tailCmovIdx, out var tailDstReg))
                {
                    var tailCaptureIdx = WritesBetween(instructions, graph.Elided, factory, i0, tailCmovIdx, objReg)
                        ? klassLoadIdx : -1;
                    if (tailCaptureIdx >= 0) graph.TypeTestCaptures[tailCaptureIdx] = objReg;
                    graph.TypeTestResults[tailCmovIdx] = new TypeTestResult(tailDstReg, objReg, tailCaptureIdx, usage);
                    recovered++;
                    i0 = tailCmovIdx;
                    continue;
                }

                var captureIdx = WritesBetween(instructions, graph.Elided, factory, i0, i6, objReg) ? klassLoadIdx : -1;
                if (captureIdx >= 0) graph.TypeTestCaptures[captureIdx] = objReg;
                graph.Elided.Add(i2);
                ElideCoreIfScratchDead(graph, instructions, indexOfVa, factory, i0, 6,
                    [depthReg, idxReg, hierReg], [i6 + 1, indexOfVa[failTarget]]);
                graph.TypeTestBranches[i6] = new TypeTestBranch(objReg, captureIdx, usage, BranchOnSuccess: false);
                recovered++;
                i0 = i6;
                continue;
            }

            // Shape B: success-branch (`[mov flag, 1]; je successTarget`) with fallthrough == failTarget.
            var hasFlagSet = false;
            var flagReg = Register.None;
            var jeIdx = i6;
            if (next6 is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate64 }
                && (next6.Op0Register.IsGPR32() || next6.Op0Register.IsGPR64())
                && next6.GetImmediate(1) == 1
                && next6.Op0Register.GetFullRegister() != targetReg
                && i6 + 1 < instructions.Count
                && !graph.Elided.Contains(i6 + 1)
                && !HasIncomingBranch(incomingBranches, i6 + 1))
            {
                hasFlagSet = true;
                flagReg = next6.Op0Register.GetFullRegister();
                jeIdx = i6 + 1;
            }

            var jeIns = instructions[jeIdx];
            if (jeIns.Mnemonic != Mnemonic.Je)
            {
                ShapeCounters.Hit($"type-test-decline:next-shape:{jeIns.Mnemonic}:flag{(hasFlagSet ? "yes" : "no")}");
                continue;
            }
            var failIdx = jeIdx + 1;
            if (failIdx >= instructions.Count || instructions[failIdx].IP != failTarget)
            {
                ShapeCounters.Hit("type-test-decline:fail-not-fallthrough");
                continue;
            }
            var successTarget = jeIns.NearBranchTarget;

            // Try Shape B2: cmov diamond fold when explicit `mov flag, 1` is present.
            if (hasFlagSet && TryMatchCmovDiamond(instructions, graph.Elided, incomingBranches, indexOfVa, factory,
                    i0, i2, jeIdx, failIdx, successTarget, flagReg, objReg,
                    depthReg, idxReg, hierReg, targetReg, klassReg,
                    () => zeroProof ??= new NativeRegisterZeroProof(graph),
                    out var cmovIdx, out var dstReg))
            {
                var captureIdx = WritesBetween(instructions, graph.Elided, factory, i0, cmovIdx, objReg) ? klassLoadIdx : -1;
                if (captureIdx >= 0) graph.TypeTestCaptures[captureIdx] = objReg;
                for (var k = i0; k < cmovIdx; k++) graph.Elided.Add(k);
                graph.TypeTestResults[cmovIdx] = new TypeTestResult(dstReg, objReg, captureIdx, usage);
                recovered++;
                i0 = cmovIdx;
                continue;
            }

            // Fallback Shape B1: keep branch semantics exact by intercepting `je successTarget` and eliding `jb`.
            if (!indexOfVa.ContainsKey(failTarget)) continue;

            var branchCaptureIdx = WritesBetween(instructions, graph.Elided, factory, i0, jeIdx, objReg) ? klassLoadIdx : -1;
            if (branchCaptureIdx >= 0) graph.TypeTestCaptures[branchCaptureIdx] = objReg;
            graph.Elided.Add(i2);
            if (indexOfVa.TryGetValue(successTarget, out var successIdx))
                ElideCoreIfScratchDead(graph, instructions, indexOfVa, factory, i0, coreLen,
                    [depthReg, idxReg, hierReg], [failIdx, successIdx],
                    overwrittenAfterCore: hasFlagSet ? flagReg : Register.None);
            graph.TypeTestBranches[jeIdx] = new TypeTestBranch(objReg, branchCaptureIdx, usage, BranchOnSuccess: true);
            recovered++;
            i0 = jeIdx;
        }

        return recovered;
    }

    /// <summary>
    /// Generic shape of a depth-compare candidate whose core did not match:
    /// which neighbouring core elements are present, so a variant matcher
    /// targets a measured form. Mnemonics and presence flags only.
    /// </summary>
    private static string CoreShapeDetail(IReadOnlyList<Instruction> instructions, int cmpIdx,
        ulong typeHierarchyOffset, ulong typeHierarchyDepthOffset)
    {
        var prev = cmpIdx > 0 ? instructions[cmpIdx - 1] : default;
        var prevDepthLoad = prev is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Memory,
            MemorySize: MemorySize.UInt8, MemoryDisplacement64: var prevDisp }
            && prevDisp == typeHierarchyDepthOffset;
        var next = cmpIdx + 1 < instructions.Count ? instructions[cmpIdx + 1].Mnemonic.ToString() : "end";
        var hierLoad = false;
        var hierCmp = false;
        var idxExt = false;
        for (var k = cmpIdx + 1; k < Math.Min(instructions.Count, cmpIdx + 9); k++)
        {
            var x = instructions[k];
            if (x is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryDisplacement64: var hierDisp }
                && hierDisp == typeHierarchyOffset)
                hierLoad = true;
            if (x is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemoryIndexScale: 8 }
                && unchecked((long)x.MemoryDisplacement64) == -8)
                hierCmp = true;
            if (x is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register })
                idxExt = true;
        }
        var cmpReg = instructions[cmpIdx].Op1Kind == OpKind.Register
            ? instructions[cmpIdx].Op1Register.IsGPR8() ? "reg8" : "regwide"
            : instructions[cmpIdx].Op1Kind.ToString();
        var seq = string.Join(",", Enumerable.Range(cmpIdx + 1, 7)
            .Select(k => k < instructions.Count ? instructions[k].Mnemonic.ToString() : "end"));
        var depthRegMatch = prevDepthLoad && instructions[cmpIdx].Op1Kind == OpKind.Register
            && prev.Op0Register.GetFullRegister() == instructions[cmpIdx].Op1Register.GetFullRegister();
        return $"type-test-core-shape:prev{(prevDepthLoad ? "depth-load" : prev.Mnemonic.ToString())}"
            + $":next{next}:cmpop{cmpReg}:hierload{(hierLoad ? "yes" : "no")}"
            + $":hiercmp{(hierCmp ? "yes" : "no")}:idxext{(idxExt ? "yes" : "no")}"
            + $":depthreg{(depthRegMatch ? "match" : "other")}:seq{seq}";
    }

    private static bool TryMatchCore(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming, int i0,
        ulong typeHierarchyOffset, ulong typeHierarchyDepthOffset,
        out Register targetReg, out Register klassReg, out Register depthReg, out Register idxReg, out Register hierReg,
        out ulong failTarget)
    {
        targetReg = klassReg = depthReg = idxReg = hierReg = Register.None;
        failTarget = 0;

        for (var k = i0 + 1; k <= i0 + 5; k++)
            if (elided.Contains(k) || HasIncomingBranch(incoming, k))
                return false;

        var dLoad = instructions[i0];
        if (dLoad is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || dLoad.MemorySize != MemorySize.UInt8
            || dLoad.MemoryIndex != Register.None
            || dLoad.MemoryDisplacement64 != typeHierarchyDepthOffset
            || !IsNonFrameGpr64(dLoad.MemoryBase))
            return false;
        targetReg = dLoad.MemoryBase;
        depthReg = dLoad.Op0Register.GetFullRegister();
        if (targetReg == depthReg) return false;

        var dCmp = instructions[i0 + 1];
        if (dCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
            || dCmp.MemorySize != MemorySize.UInt8
            || dCmp.MemoryIndex != Register.None
            || dCmp.MemoryDisplacement64 != typeHierarchyDepthOffset
            || !IsNonFrameGpr64(dCmp.MemoryBase)
            || !dCmp.Op1Register.IsGPR8()
            || dCmp.Op1Register.GetFullRegister() != depthReg
            || dCmp.MemoryBase == targetReg)
            return false;
        klassReg = dCmp.MemoryBase;
        var depth8 = dCmp.Op1Register;

        var jb = instructions[i0 + 2];
        if (jb.Mnemonic != Mnemonic.Jb) return false;
        failTarget = jb.NearBranchTarget;

        // The index widening and hierarchy load are independent; the
        // compiler emits them in either order. In the swapped order the
        // hierarchy load must not clobber the depth register the widening
        // still has to read.
        var first = instructions[i0 + 3];
        var second = instructions[i0 + 4];
        var swapped = first.Mnemonic == Mnemonic.Mov && second.Mnemonic == Mnemonic.Movzx;
        var idxExt = swapped ? second : first;
        var hLoad = swapped ? first : second;
        if (idxExt is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || idxExt.Op1Register != depth8
            || !(idxExt.Op0Register.IsGPR32() || idxExt.Op0Register.IsGPR64()))
            return false;
        idxReg = idxExt.Op0Register.GetFullRegister();

        if (hLoad is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || !hLoad.Op0Register.IsGPR64()
            || hLoad.MemorySize != MemorySize.UInt64
            || hLoad.MemoryBase != klassReg
            || hLoad.MemoryIndex != Register.None
            || hLoad.MemoryDisplacement64 != typeHierarchyOffset)
            return false;
        hierReg = hLoad.Op0Register.GetFullRegister();
        if (hierReg == targetReg || hierReg == idxReg) return false;
        if (swapped && hierReg == depthReg) return false;

        var hCmp = instructions[i0 + 5];
        if (hCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
            || hCmp.MemorySize != MemorySize.UInt64
            || hCmp.MemoryBase != hierReg
            || hCmp.MemoryIndex != idxReg
            || hCmp.MemoryIndexScale != 8
            || unchecked((long)hCmp.MemoryDisplacement64) != -8
            || hCmp.Op1Register != targetReg)
            return false;

        if (swapped) ShapeCounters.Hit("type-test-core-swapped");
        return true;
    }

    private static bool TryMatchWin32Core(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming, int i0,
        ulong typeHierarchyOffset, ulong typeHierarchyDepthOffset,
        out Register targetReg, out Register klassReg, out Register depthReg, out Register idxReg, out Register hierReg,
        out ulong failTarget, out int coreLen, out Register reloadObjReg)
    {
        targetReg = klassReg = depthReg = idxReg = hierReg = reloadObjReg = Register.None;
        failTarget = 0;
        coreLen = 6;

        for (var k = i0 + 1; k <= i0 + 5; k++)
            if (elided.Contains(k) || HasIncomingBranch(incoming, k))
                return false;

        var dLoad = instructions[i0];
        var dCmp = instructions[i0 + 1];
        Register depth8;
        if (dLoad is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            && dLoad.Op0Register.IsGPR8()
            && dLoad.MemorySize == MemorySize.UInt8
            && dLoad.MemoryIndex == Register.None
            && dLoad.MemoryDisplacement32 == typeHierarchyDepthOffset
            && IsNonFrameGpr32(dLoad.MemoryBase))
        {
            // MSVC Win32: mov cl, [klass+depth]; cmp cl, [target+depth]
            klassReg = dLoad.MemoryBase.GetFullRegister();
            depth8 = dLoad.Op0Register;
            depthReg = depth8.GetFullRegister();
            if (dCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                || dCmp.Op0Register != depth8
                || dCmp.MemorySize != MemorySize.UInt8
                || dCmp.MemoryIndex != Register.None
                || dCmp.MemoryDisplacement32 != typeHierarchyDepthOffset
                || !IsNonFrameGpr32(dCmp.MemoryBase))
                return false;
            targetReg = dCmp.MemoryBase.GetFullRegister();
        }
        else if (dLoad is { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            && dLoad.MemorySize == MemorySize.UInt8
            && dLoad.MemoryIndex == Register.None
            && dLoad.MemoryDisplacement32 == typeHierarchyDepthOffset
            && IsNonFrameGpr32(dLoad.MemoryBase))
        {
            // Variant: movzx depthReg, [target+depth]; cmp [klass+depth], depth8
            targetReg = dLoad.MemoryBase.GetFullRegister();
            depthReg = dLoad.Op0Register.GetFullRegister();
            if (dCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
                || dCmp.MemorySize != MemorySize.UInt8
                || dCmp.MemoryIndex == Register.None
                || dCmp.MemoryDisplacement32 != typeHierarchyDepthOffset
                || !IsNonFrameGpr32(dCmp.MemoryBase)
                || !dCmp.Op1Register.IsGPR8()
                || dCmp.Op1Register.GetFullRegister() != depthReg)
                return false;
            klassReg = dCmp.MemoryBase.GetFullRegister();
            depth8 = dCmp.Op1Register;
        }
        else return false;

        if (targetReg == klassReg) return false;

        var jb = instructions[i0 + 2];
        if (jb.Mnemonic != Mnemonic.Jb) return false;
        failTarget = jb.NearBranchTarget;

        var hierBaseReg = klassReg;
        var restStart = i0 + 3;
        if (depthReg == klassReg)
        {
            // MSVC register-pressure 7-instruction core: `mov al, [eax+depth]` clobbered eax,
            // so `mov eax, [edx]` reloads the klass pointer right after `jb`.
            if (i0 + 6 >= instructions.Count || elided.Contains(i0 + 6) || HasIncomingBranch(incoming, i0 + 6))
                return false;
            var reload = instructions[i0 + 3];
            if (reload is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                || !reload.Op0Register.IsGPR32()
                || reload.MemorySize != MemorySize.UInt32
                || reload.MemoryIndex != Register.None
                || reload.MemoryDisplacement32 != 0
                || !IsNonFrameGpr32(reload.MemoryBase))
                return false;
            hierBaseReg = reload.Op0Register.GetFullRegister();
            reloadObjReg = reload.MemoryBase.GetFullRegister();
            if (hierBaseReg == targetReg || hierBaseReg == reloadObjReg) return false;
            restStart = i0 + 4;
            coreLen = 7;
        }

        var first = instructions[restStart];
        var second = instructions[restStart + 1];
        var swapped = first.Mnemonic == Mnemonic.Mov && second.Mnemonic == Mnemonic.Movzx;
        var idxExt = swapped ? second : first;
        var hLoad = swapped ? first : second;

        var idxFromMem = idxExt is { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            && idxExt.Op0Register.IsGPR32()
            && idxExt.MemorySize == MemorySize.UInt8
            && idxExt.MemoryIndex == Register.None
            && idxExt.MemoryDisplacement32 == typeHierarchyDepthOffset
            && idxExt.MemoryBase.GetFullRegister() == targetReg;
        var idxFromReg = idxExt is { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && idxExt.Op0Register.IsGPR32()
            && idxExt.Op1Register == depth8;
        if (!idxFromMem && !idxFromReg) return false;
        idxReg = idxExt.Op0Register.GetFullRegister();

        if (hLoad is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || !hLoad.Op0Register.IsGPR32()
            || hLoad.MemorySize != MemorySize.UInt32
            || hLoad.MemoryBase.GetFullRegister() != hierBaseReg
            || hLoad.MemoryIndex != Register.None
            || hLoad.MemoryDisplacement32 != typeHierarchyOffset)
            return false;
        hierReg = hLoad.Op0Register.GetFullRegister();
        if (hierReg == targetReg || hierReg == idxReg) return false;
        if (swapped && idxFromReg && hierReg == depthReg) return false;

        var hCmp = instructions[restStart + 2];
        if (hCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
            || hCmp.MemorySize != MemorySize.UInt32
            || hCmp.MemoryBase.GetFullRegister() != hierReg
            || hCmp.MemoryIndex.GetFullRegister() != idxReg
            || hCmp.MemoryIndexScale != 4
            || unchecked((int)hCmp.MemoryDisplacement32) != -4
            || hCmp.Op1Register.GetFullRegister() != targetReg)
            return false;

        return true;
    }

    private static bool TryResolveWin32Sources(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        InstructionInfoFactory factory, Func<ulong, MetadataUsage?> tryGetUsage, int i0,
        Register targetReg, Register klassReg,
        out int klassLoadIdx, out Register objReg, out MetadataUsage usage)
    {
        klassLoadIdx = -1;
        objReg = Register.None;
        usage = default;
        var foundTarget = false;
        var foundKlass = false;

        var pos = i0 - 1;
        for (var steps = 0; steps < MaxBackwardSteps && pos >= 0; steps++)
        {
            if (!elided.Contains(pos))
            {
                var ins = instructions[pos];
                var info = factory.GetInfo(ins);

                if (!foundTarget && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == targetReg
                    && ins.MemoryBase == Register.None
                    && ins.MemoryIndex == Register.None
                    && ins.MemoryDisplacement32 != 0
                    && tryGetUsage(ins.MemoryDisplacement32) is { Kind: MetadataUsageKind.TypeInfo } u)
                {
                    usage = u;
                    foundTarget = true;
                }
                else if (!foundTarget && WritesRegister(info, targetReg))
                    return false;

                if (!foundKlass && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == klassReg
                    && ins.MemorySize == MemorySize.UInt32
                    && ins.MemoryIndex == Register.None
                    && ins.MemoryDisplacement32 == 0
                    && IsNonFrameGpr32(ins.MemoryBase))
                {
                    klassLoadIdx = pos;
                    objReg = ins.MemoryBase.GetFullRegister();
                    foundKlass = true;
                }
                else if (!foundKlass && WritesRegister(info, klassReg))
                    return false;

                if (foundTarget && foundKlass) return true;

                if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                    return false;
            }

            if (incoming.TryGetValue(pos, out var preds) && preds.Count > 0)
            {
                if (preds.Count == 1 && (pos == 0 || instructions[pos - 1].FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt))
                {
                    pos = preds[0] - 1;
                    continue;
                }
                return false;
            }

            if (pos == 0) break;
            var prev = instructions[pos - 1];
            if (prev.FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt)
                return false;
            pos--;
        }

        return false;
    }

    private static bool TryResolveSources(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        InstructionInfoFactory factory, Func<ulong, MetadataUsage?> tryGetUsage, int i0,
        Register targetReg, Register klassReg,
        out int klassLoadIdx, out Register objReg, out MetadataUsage usage)
    {
        klassLoadIdx = -1;
        objReg = Register.None;
        usage = default;
        var foundTarget = false;
        var foundKlass = false;

        var pos = i0 - 1;
        for (var steps = 0; steps < MaxBackwardSteps && pos >= 0; steps++)
        {
            if (!elided.Contains(pos))
            {
                var ins = instructions[pos];
                var info = factory.GetInfo(ins);

                if (!foundTarget && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == targetReg
                    && ins.IsIPRelativeMemoryOperand
                    && tryGetUsage(ins.IPRelativeMemoryAddress) is { Kind: MetadataUsageKind.TypeInfo } u)
                {
                    usage = u;
                    foundTarget = true;
                }
                else if (!foundTarget && WritesRegister(info, targetReg))
                    return false;

                if (!foundKlass && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == klassReg
                    && ins.MemorySize == MemorySize.UInt64
                    && ins.MemoryIndex == Register.None
                    && ins.MemoryDisplacement64 == 0
                    && IsNonFrameGpr64(ins.MemoryBase))
                {
                    klassLoadIdx = pos;
                    objReg = ins.MemoryBase;
                    foundKlass = true;
                }
                else if (!foundKlass && WritesRegister(info, klassReg))
                    return false;

                if (foundTarget && foundKlass) return true;

                if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                    return false;
            }

            if (incoming.TryGetValue(pos, out var preds) && preds.Count > 0)
            {
                // Follow a single incoming branch edge across a hoisted null-check (e.g. `jne` around null fallback).
                if (preds.Count == 1 && (pos == 0 || instructions[pos - 1].FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt))
                {
                    pos = preds[0] - 1;
                    continue;
                }
                return false;
            }

            if (pos == 0) break;
            var prev = instructions[pos - 1];
            if (prev.FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt)
                return false;
            pos--;
        }

        return false;
    }

    /// <summary>
    /// Shape A2: <c>jne fail</c> where the fallthrough (success) and fail
    /// blocks each end in the same <c>xor dst,dst; mov/xor flag; test
    /// flag,flag; cmovne dst,obj</c> tail, differing only in the flag value.
    /// The flag is a compile-time constant on each path, so both tails are
    /// the single value <c>obj as T</c>. On success the core, branch, and
    /// both tails (except the success cmov, which carries the result) are
    /// elided; any other predecessor, a live scratch register after either
    /// tail, or a tail shape deviation declines to the branch form.
    /// </summary>
    private static bool TryMatchDuplicatedCmovTails(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        Dictionary<ulong, int> indexOfVa, InstructionInfoFactory factory,
        int i0, int jneIdx, Register objReg,
        Register depthReg, Register idxReg, Register hierReg, Register targetReg, Register klassReg,
        out int cmovIdx, out Register dstReg)
    {
        cmovIdx = -1;
        dstReg = Register.None;
        if (EnvSwitches.IsOn(EnvSwitches.NoTypetestDupTail)) return false;
        var failIdx = indexOfVa[instructions[jneIdx].NearBranchTarget];
        // The fail block's only predecessors may be this jne and the
        // core's depth jb, which targets the same fail block.
        if (incoming.TryGetValue(failIdx, out var failPreds)
            && failPreds.Any(p => p != jneIdx && p != i0 + 2))
        {
            ShapeCounters.Hit("type-test-dup-tail-decline:fail-preds");
            return false;
        }
        // Joined form: success sets the flag and jumps to a shared
        // test/cmov tail; fail clears the flag and falls (or jumps) into
        // the same tail.
        if (TryMatchJoinedCmovTail(instructions, elided, incoming, indexOfVa, factory,
                i0, jneIdx, failIdx, objReg, depthReg, idxReg, hierReg, targetReg, klassReg,
                out cmovIdx, out dstReg))
            return true;
        if (!TryMatchCmovTail(instructions, elided, incoming, jneIdx + 1, objReg, expectFlagSet: true,
                out var succCmov, out var succDst, out var succFlag))
        {
            ShapeCounters.Hit("type-test-dup-tail-decline:succ-tail");
            if (ShapeCounters.Enabled)
                ShapeCounters.Hit("type-test-dup-tail-succ-shape:" + string.Join(",",
                    Enumerable.Range(jneIdx + 1, 5).Select(k =>
                        k < instructions.Count ? instructions[k].Mnemonic.ToString() : "end")));
            return false;
        }
        if (!TryMatchCmovTail(instructions, elided, incoming, failIdx, objReg, expectFlagSet: false,
                out var failCmov, out var failDst, out var failFlag))
        {
            ShapeCounters.Hit("type-test-dup-tail-decline:fail-tail");
            if (ShapeCounters.Enabled)
                ShapeCounters.Hit("type-test-dup-tail-fail-shape:" + string.Join(",",
                    Enumerable.Range(failIdx, 5).Select(k =>
                        k < instructions.Count ? instructions[k].Mnemonic.ToString() : "end")));
            return false;
        }
        if (succDst != failDst || succFlag != failFlag || succDst == objReg
            || succFlag == objReg || succFlag == succDst)
        {
            ShapeCounters.Hit("type-test-dup-tail-decline:reg-mismatch");
            return false;
        }

        // Every scratch/flag register the sequence writes (other than the
        // result) must be dead after both tails, or eliding would delete a
        // value a successor still reads.
        var scratch = new HashSet<Register> { succFlag, depthReg, idxReg, hierReg, targetReg, klassReg };
        scratch.Remove(succDst);
        foreach (var reg in scratch)
            if (!IsDeadAfter(instructions, elided, indexOfVa, factory, succCmov + 1, reg,
                    callKillsVolatile: true, maxSteps: 256)
                || !IsDeadAfter(instructions, elided, indexOfVa, factory, failCmov + 1, reg,
                    callKillsVolatile: true, maxSteps: 256))
            {
                ShapeCounters.Hit("type-test-dup-tail-decline:scratch-live");
                return false;
            }

        for (var k = i0; k < succCmov; k++) elided.Add(k);
        for (var k = failIdx; k <= failCmov; k++) elided.Add(k);
        cmovIdx = succCmov;
        dstReg = succDst;
        ShapeCounters.Hit("type-test-dup-tail");
        return true;
    }

    private static bool TryMatchJoinedCmovTail(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        Dictionary<ulong, int> indexOfVa, InstructionInfoFactory factory,
        int i0, int jneIdx, int failIdx, Register objReg,
        Register depthReg, Register idxReg, Register hierReg, Register targetReg, Register klassReg,
        out int cmovIdx, out Register dstReg)
    {
        cmovIdx = -1;
        dstReg = Register.None;
        var succIdx = jneIdx + 1;
        if (succIdx + 1 >= instructions.Count || elided.Contains(succIdx) || elided.Contains(succIdx + 1)
            || HasIncomingBranch(incoming, succIdx + 1))
            return false;
        // success: mov flag, 1; jmp join
        var setFlag = instructions[succIdx];
        if (setFlag is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register,
                Op1Kind: OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate64 }
            || !(setFlag.Op0Register.IsGPR8() || setFlag.Op0Register.IsGPR32() || setFlag.Op0Register.IsGPR64())
            || setFlag.GetImmediate(1) != 1)
            return false;
        var flagReg = setFlag.Op0Register.GetFullRegister();
        var jmp = instructions[succIdx + 1];
        if (jmp.Mnemonic != Mnemonic.Jmp || !indexOfVa.TryGetValue(jmp.NearBranchTarget, out var joinIdx))
            return false;
        // fail: xor flag, flag; then fallthrough or jmp to the same join.
        if (failIdx >= instructions.Count || elided.Contains(failIdx)
            || !IsXorSelf(instructions[failIdx], flagReg))
            return false;
        var failEnd = failIdx;
        if (failIdx + 1 != joinIdx)
        {
            if (failIdx + 1 >= instructions.Count || elided.Contains(failIdx + 1)
                || HasIncomingBranch(incoming, failIdx + 1)
                || instructions[failIdx + 1].Mnemonic != Mnemonic.Jmp
                || instructions[failIdx + 1].NearBranchTarget != jmp.NearBranchTarget)
                return false;
            failEnd = failIdx + 1;
        }
        // The join's only predecessors are the success jump and the fail
        // path (fallthrough is not a branch predecessor).
        if (incoming.TryGetValue(joinIdx, out var joinPreds)
            && joinPreds.Any(p => p != succIdx + 1 && p != failEnd))
            return false;
        // join tail: xor dst,dst and test flag,flag in either order, then
        // cmovne dst,obj.
        Register? dst = null;
        var sawTest = false;
        var k = joinIdx;
        for (; k < Math.Min(instructions.Count, joinIdx + 3); k++)
        {
            if (elided.Contains(k) || (k > joinIdx && HasIncomingBranch(incoming, k))) return false;
            var ins = instructions[k];
            if (ins.Mnemonic == Mnemonic.Cmovne) break;
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register
                && (ins.Op0Register.IsGPR32() || ins.Op0Register.IsGPR64())
                && dst is null)
                dst = ins.Op0Register.GetFullRegister();
            else if (ins is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                     && ins.Op0Register == ins.Op1Register
                     && ins.Op0Register.GetFullRegister() == flagReg && !sawTest)
                sawTest = true;
            else return false;
        }
        if (dst is null || !sawTest || k >= instructions.Count) return false;
        var cmov = instructions[k];
        if (cmov is not { Mnemonic: Mnemonic.Cmovne, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || cmov.Op0Register.GetFullRegister() != dst.Value
            || cmov.Op1Register.GetFullRegister() != objReg
            || dst.Value == objReg || flagReg == objReg || flagReg == dst.Value)
            return false;

        var scratch = new HashSet<Register> { flagReg, depthReg, idxReg, hierReg, targetReg, klassReg };
        scratch.Remove(dst.Value);
        foreach (var reg in scratch)
            if (!IsDeadAfter(instructions, elided, indexOfVa, factory, k + 1, reg,
                    callKillsVolatile: true, maxSteps: 256))
            {
                ShapeCounters.Hit("type-test-joined-tail-decline:scratch-live");
                return false;
            }

        for (var x = i0; x <= jneIdx; x++) elided.Add(x);
        elided.Add(succIdx);
        elided.Add(succIdx + 1);
        for (var x = failIdx; x <= failEnd; x++) elided.Add(x);
        for (var x = joinIdx; x < k; x++) elided.Add(x);
        cmovIdx = k;
        dstReg = dst.Value;
        ShapeCounters.Hit("type-test-joined-tail");
        return true;
    }

    private static bool TryMatchCmovTail(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        int start, Register objReg, bool expectFlagSet,
        out int cmovIdx, out Register dstReg, out Register flagReg)
    {
        cmovIdx = -1;
        dstReg = Register.None;
        flagReg = Register.None;
        // xor dst,dst and the flag write are independent; either order.
        for (var k = start; k < start + 4; k++)
            if (k >= instructions.Count || elided.Contains(k) || (k > start && HasIncomingBranch(incoming, k)))
                return false;
        var a = instructions[start];
        var b = instructions[start + 1];
        Register? dst = null;
        Register? flag = null;
        foreach (var ins in new[] { a, b })
        {
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register
                && (ins.Op0Register.IsGPR8() || ins.Op0Register.IsGPR32() || ins.Op0Register.IsGPR64()))
            {
                // xor flag,flag (fail) vs xor dst,dst: told apart by which
                // register the test/cmov below consume; tentatively the
                // first xor is dst, a second xor is the flag clear. A byte
                // xor can only be the flag clear, never the result preset.
                if (dst is null && !ins.Op0Register.IsGPR8()) dst = ins.Op0Register.GetFullRegister();
                else if (flag is null && !expectFlagSet) flag = ins.Op0Register.GetFullRegister();
                else return false;
            }
            else if (expectFlagSet && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register,
                         Op1Kind: OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate64 }
                     && (ins.Op0Register.IsGPR8() || ins.Op0Register.IsGPR32() || ins.Op0Register.IsGPR64())
                     && ins.GetImmediate(1) == 1)
            {
                if (flag is not null) return false;
                flag = ins.Op0Register.GetFullRegister();
            }
            else return false;
        }
        if (dst is null || flag is null) return false;
        var test = instructions[start + 2];
        if (test is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || test.Op0Register != test.Op1Register
            || test.Op0Register.GetFullRegister() != flag.Value)
            return false;
        var cmov = instructions[start + 3];
        if (cmov is not { Mnemonic: Mnemonic.Cmovne, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || cmov.Op0Register.GetFullRegister() != dst.Value
            || cmov.Op1Register.GetFullRegister() != objReg)
            return false;
        cmovIdx = start + 3;
        dstReg = dst.Value;
        flagReg = flag.Value;
        return true;
    }

    private static bool TryMatchCmovDiamond(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        Dictionary<ulong, int> indexOfVa, InstructionInfoFactory factory,
        int i0, int i2, int jeIdx, int failIdx, ulong successTarget,
        Register flagReg, Register objReg,
        Register depthReg, Register idxReg, Register hierReg, Register targetReg, Register klassReg,
        Func<NativeRegisterZeroProof> getZeroProof,
        out int cmovIdx, out Register dstReg)
    {
        cmovIdx = -1;
        dstReg = Register.None;

        if (!indexOfVa.TryGetValue(successTarget, out var succIdx) || succIdx != failIdx + 1)
            return false;
        if (succIdx + 2 >= instructions.Count) return false;
        if (elided.Contains(failIdx) || elided.Contains(succIdx) || elided.Contains(succIdx + 1) || elided.Contains(succIdx + 2))
            return false;

        // Fail and success blocks must have no predecessors from outside this diamond.
        if (!OnlyPredecessorsIn(incoming, failIdx, i2)) return false;
        if (!OnlyPredecessorsIn(incoming, succIdx, jeIdx)) return false;
        if (HasIncomingBranch(incoming, succIdx + 1) || HasIncomingBranch(incoming, succIdx + 2)) return false;

        // fail: mov flag, zeroReg  OR  xor flag, flag
        var failIns = instructions[failIdx];
        var zeroReg = Register.None;
        if (IsXorSelf(failIns, flagReg))
        {
            // ok, no external zeroReg needed
        }
        else if (failIns is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && failIns.Op0Register.GetFullRegister() == flagReg
            && (failIns.Op1Register.IsGPR32() || failIns.Op1Register.IsGPR64()))
        {
            zeroReg = failIns.Op1Register.GetFullRegister();
            if (!getZeroProof().IsZeroBefore(failIdx, zeroReg))
                return false;
        }
        else return false;

        // succ+0: test flag, flag
        var testIns = instructions[succIdx];
        if (testIns is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || testIns.Op0Register != testIns.Op1Register
            || testIns.Op0Register.GetFullRegister() != flagReg)
            return false;

        // succ+1: mov dst, zeroReg  OR  xor dst, dst
        var movDst = instructions[succIdx + 1];
        if (movDst is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && movDst.Op0Register.IsGPR64()
            && (movDst.Op1Register.IsGPR32() || movDst.Op1Register.IsGPR64()))
        {
            dstReg = movDst.Op0Register.GetFullRegister();
            var dstZeroReg = movDst.Op1Register.GetFullRegister();
            if (zeroReg != Register.None && dstZeroReg != zeroReg) return false;
            if (zeroReg == Register.None && !getZeroProof().IsZeroBefore(succIdx + 1, dstZeroReg)) return false;
        }
        else if (movDst is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && movDst.Op0Register == movDst.Op1Register
            && (movDst.Op0Register.IsGPR32() || movDst.Op0Register.IsGPR64()))
        {
            dstReg = movDst.Op0Register.GetFullRegister();
        }
        else return false;

        // succ+2: cmovne dst, objReg
        var cmov = instructions[succIdx + 2];
        if (cmov is not { Mnemonic: Mnemonic.Cmovne, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || cmov.Op0Register.GetFullRegister() != dstReg
            || cmov.Op1Register.GetFullRegister() != objReg
            || dstReg == objReg)
            return false;

        cmovIdx = succIdx + 2;

        // Require all scratch/flag regs written in the diamond (other than dst) to be overwritten before read.
        var scratch = new HashSet<Register> { flagReg, depthReg, idxReg, hierReg, targetReg, klassReg };
        scratch.Remove(dstReg);
        foreach (var reg in scratch)
            if (!IsDeadAfter(instructions, elided, indexOfVa, factory, cmovIdx + 1, reg))
                return false;

        return true;
    }

    /// <summary>
    /// Elides the whole hierarchy core (depth load/compare, index widening,
    /// hierarchy load/compare) when every register it writes is dead at both
    /// branch successors. Without this the recovered branch still spills the
    /// depth/hierarchy scratch values as native residue at the block exit.
    /// A scratch register read, conditionally written, or returned on any
    /// successor path keeps the core visible. Kill-switch
    /// <c>IL2CPPSTUDIO_NO_TYPETEST_CORE_ELIDE=1</c> ablates the elision.
    /// </summary>
    private static void ElideCoreIfScratchDead(
        BlockGraph graph, IReadOnlyList<Instruction> instructions, Dictionary<ulong, int> indexOfVa,
        InstructionInfoFactory factory, int i0, int coreLen, Register[] scratch, int[] successorStarts,
        Register overwrittenAfterCore = Register.None)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoTypetestCoreElide)) return;
        foreach (var reg in scratch.Distinct())
        {
            if (reg == overwrittenAfterCore) continue;
            foreach (var start in successorStarts)
                if (!IsDeadAfter(instructions, graph.Elided, indexOfVa, factory, start, reg,
                        callKillsVolatile: true, maxSteps: 256))
                {
                    ShapeCounters.Hit("type-test-core-elide-decline:scratch-live");
                    return;
                }
        }
        for (var k = i0; k < i0 + coreLen; k++) graph.Elided.Add(k);
        ShapeCounters.Hit("type-test-core-elided");
    }

    private static bool IsDeadAfter(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<ulong, int> indexOfVa,
        InstructionInfoFactory factory, int startIdx, Register reg,
        bool callKillsVolatile = false, int maxSteps = 64)
    {
        var visited = new HashSet<int>();
        var work = new Stack<int>();
        work.Push(startIdx);
        var steps = 0;
        while (work.TryPop(out var idx))
        {
            if (idx < 0 || idx >= instructions.Count || !visited.Add(idx)) continue;
            if (++steps > maxSteps) return false;
            if (elided.Contains(idx))
            {
                work.Push(idx + 1);
                continue;
            }
            var ins = instructions[idx];
            var info = factory.GetInfo(ins);
            if (ReadsRegister(info, reg)) return false;
            // A conditional write may leave the scratch value in place, so a
            // later read could still observe it: decline rather than guess.
            if (info.GetUsedRegisters().Any(u => u.Register.GetFullRegister() == reg
                    && u.Access is OpAccess.CondWrite or OpAccess.ReadCondWrite))
                return false;
            if (WritesRegister(info, reg)) continue;
            if (ins.FlowControl == FlowControl.Return)
                return reg != Register.RAX;
            if (ins.FlowControl == FlowControl.Interrupt) continue;
            if (ins.FlowControl == FlowControl.Call || ins.FlowControl == FlowControl.IndirectCall)
            {
                // A volatile scratch register is clobbered by the call, so no
                // later read can observe the core's value on this path. A
                // nonvolatile register survives and must be scanned past.
                if (callKillsVolatile && IsVolatileScratch(reg)) continue;
                if (callKillsVolatile)
                {
                    work.Push(idx + 1);
                    continue;
                }
                return false;
            }
            if (ins.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (indexOfVa.TryGetValue(ins.NearBranchTarget, out var t)) work.Push(t);
                else return false;
                continue;
            }
            if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                if (indexOfVa.TryGetValue(ins.NearBranchTarget, out var t)) work.Push(t);
                else return false;
                work.Push(idx + 1);
                continue;
            }
            if (ins.FlowControl == FlowControl.IndirectBranch) return false;
            work.Push(idx + 1);
        }
        return true;
    }

    private static bool IsVolatileScratch(Register reg) =>
        reg is Register.RAX or Register.RCX or Register.RDX
            || (ArgumentLocations.Abi != NativeAbi.Win32 && reg is >= Register.R8 and <= Register.R11);

    private static bool IsXorSelf(Instruction ins, Register fullReg) =>
        ins is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && ins.Op0Register == ins.Op1Register
        && ins.Op0Register.GetFullRegister() == fullReg;

    private static bool IsNonFrameGpr64(Register reg) =>
        reg.IsGPR64() && reg != Register.RSP && reg != Register.RBP;

    private static bool IsNonFrameGpr32(Register reg) =>
        reg.IsGPR32() && reg != Register.ESP && reg != Register.EBP;

    private static bool WritesBetween(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, InstructionInfoFactory factory,
        int start, int endExclusive, Register fullReg)
    {
        for (var k = start; k < endExclusive; k++)
        {
            if (elided.Contains(k)) continue;
            if (WritesRegister(factory.GetInfo(instructions[k]), fullReg)) return true;
        }
        return false;
    }

    private static bool ReadsRegister(InstructionInfo info, Register fullReg)
    {
        foreach (var r in info.GetUsedRegisters())
            if (r.Access != OpAccess.Write && r.Access != OpAccess.CondWrite && r.Access != OpAccess.NoMemAccess
                && r.Register.GetFullRegister() == fullReg)
                return true;
        return false;
    }

    private static bool WritesRegister(InstructionInfo info, Register fullReg)
    {
        foreach (var r in info.GetUsedRegisters())
            if (r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite
                && r.Register.GetFullRegister() == fullReg)
                return true;
        return false;
    }

    private static Dictionary<int, List<int>> BuildIncomingBranches(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<ulong, int> indexOfVa)
    {
        var map = new Dictionary<int, List<int>>();
        for (var i = 0; i < instructions.Count; i++)
        {
            if (elided.Contains(i)) continue;
            var ins = instructions[i];
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && indexOfVa.TryGetValue(ins.NearBranchTarget, out var targetIdx))
            {
                if (!map.TryGetValue(targetIdx, out var list)) map[targetIdx] = list = [];
                list.Add(i);
            }
        }
        return map;
    }

    private static bool HasIncomingBranch(Dictionary<int, List<int>> incoming, int idx) =>
        incoming.TryGetValue(idx, out var list) && list.Count > 0;

    private static bool OnlyPredecessorsIn(Dictionary<int, List<int>> incoming, int idx, int allowedSource) =>
        !incoming.TryGetValue(idx, out var list) || list.All(p => p == allowedSource);

    /// <summary>
    /// Recovers and elides Win64 inlined <c>stelem.ref</c> covariance checks (including Unity 7000
    /// <c>v112</c> where <c>typeHierarchyDepth</c> is at <c>0x130</c> and <c>typeHierarchy</c> at
    /// <c>0xA8</c>). Elides only when the full fast-path equality/hierarchy test, the <c>IsInst</c>
    /// slow path trapping on null, and a subsequent store into the same array are all proven so CIL
    /// <c>stelem.ref</c> rechecks covariance identically.
    /// </summary>
    internal static int RecoverInlinedStelemCovarianceChecks(
        BlockGraph graph,
        int elementClassOffset,
        ulong typeHierarchyOffset,
        ulong typeHierarchyDepthOffset,
        Func<ulong, Runtime.RuntimeHelperKind> callKind,
        Func<ulong, bool> isTrapVa)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64) return 0;
        var instructions = graph.Instructions;
        if (instructions.Count < 16) return 0;

        var indexOfVa = new Dictionary<ulong, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++) indexOfVa[instructions[i].IP] = i;

        var incoming = BuildIncomingBranches(instructions, graph.Elided, indexOfVa);
        var factory = new InstructionInfoFactory();
        var recovered = 0;

        for (var i0 = 2; i0 + 12 < instructions.Count; i0++)
        {
            if (graph.Elided.Contains(i0)) continue;

            // Core fast path:
            //   cmp byte [elemKlass + depthOff], 0
            //   je slowPath
            //   movzx depthReg, byte [elemKlass + depthOff]
            //   cmp [valKlass + depthOff], depth8
            //   jb slowPath
            //   (movzx idxReg, depth8  AND  mov hierReg, [valKlass + hierOff])
            //   cmp [hierReg + idxReg*8 - 8], elemKlass
            //   je storeTarget
            var c0 = instructions[i0];
            if (c0 is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt8,
                    MemoryIndex: Register.None }
                || c0.MemoryDisplacement64 != typeHierarchyDepthOffset
                || c0.Op1Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32)
                || c0.GetImmediate(1) != 0
                || !IsNonFrameGpr64(c0.MemoryBase))
                continue;
            var elemKlassReg = c0.MemoryBase;

            var jeSlow = instructions[i0 + 1];
            if (jeSlow.Mnemonic != Mnemonic.Je || !indexOfVa.TryGetValue(jeSlow.NearBranchTarget, out var slowIdx))
                continue;
            var slowVa = jeSlow.NearBranchTarget;

            var dLoad = instructions[i0 + 2];
            if (dLoad is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt8, MemoryIndex: Register.None }
                || dLoad.MemoryBase != elemKlassReg
                || dLoad.MemoryDisplacement64 != typeHierarchyDepthOffset)
                continue;
            var depthReg = dLoad.Op0Register.GetFullRegister();

            var dCmp = instructions[i0 + 3];
            if (dCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register,
                    MemorySize: MemorySize.UInt8, MemoryIndex: Register.None }
                || dCmp.MemoryDisplacement64 != typeHierarchyDepthOffset
                || !dCmp.Op1Register.IsGPR8()
                || dCmp.Op1Register.GetFullRegister() != depthReg
                || !IsNonFrameGpr64(dCmp.MemoryBase)
                || dCmp.MemoryBase == elemKlassReg)
                continue;
            var valKlassReg = dCmp.MemoryBase;
            var depth8 = dCmp.Op1Register;

            var jbSlow = instructions[i0 + 4];
            if (jbSlow.Mnemonic != Mnemonic.Jb || jbSlow.NearBranchTarget != slowVa)
                continue;

            var first = instructions[i0 + 5];
            var second = instructions[i0 + 6];
            var swapped = first.Mnemonic == Mnemonic.Mov && second.Mnemonic == Mnemonic.Movzx;
            var idxExt = swapped ? second : first;
            var hLoad = swapped ? first : second;

            if (idxExt is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                || idxExt.Op1Register != depth8
                || !(idxExt.Op0Register.IsGPR32() || idxExt.Op0Register.IsGPR64()))
                continue;
            var idxReg = idxExt.Op0Register.GetFullRegister();

            if (hLoad is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt64, MemoryIndex: Register.None }
                || !hLoad.Op0Register.IsGPR64()
                || hLoad.MemoryBase != valKlassReg
                || hLoad.MemoryDisplacement64 != typeHierarchyOffset)
                continue;
            var hierReg = hLoad.Op0Register.GetFullRegister();
            if (hierReg == elemKlassReg || hierReg == idxReg) continue;

            var hCmp = instructions[i0 + 7];
            if (hCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register,
                    MemorySize: MemorySize.UInt64, MemoryIndexScale: 8 }
                || hCmp.MemoryBase != hierReg
                || hCmp.MemoryIndex != idxReg
                || unchecked((long)hCmp.MemoryDisplacement64) != -8
                || hCmp.Op1Register != elemKlassReg)
                continue;

            var jeStore = instructions[i0 + 8];
            if (jeStore.Mnemonic != Mnemonic.Je || !indexOfVa.TryGetValue(jeStore.NearBranchTarget, out var storeIdx))
                continue;
            var storeVa = jeStore.NearBranchTarget;

            // Backward proof: cmp valKlass, elemKlass; je storeTarget; preceded by
            // mov arrKlass, [arr]; mov valKlass, [val]; mov elemKlass, [arrKlass + elementClassOffset].
            if (i0 < 2) continue;
            var eqJe = instructions[i0 - 1];
            var eqCmp = instructions[i0 - 2];
            if (eqJe.Mnemonic != Mnemonic.Je || eqJe.NearBranchTarget != storeVa) continue;
            if (eqCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }) continue;
            var eq0 = eqCmp.Op0Register.GetFullRegister();
            var eq1 = eqCmp.Op1Register.GetFullRegister();
            if (!((eq0 == valKlassReg && eq1 == elemKlassReg) || (eq0 == elemKlassReg && eq1 == valKlassReg)))
                continue;

            var elemLoadIdx = -1;
            var valKlassLoadIdx = -1;
            var arrKlassLoadIdx = -1;
            var arrKlassReg = Register.None;
            var arrReg = Register.None;
            var valReg = Register.None;
            var backLimit = Math.Max(0, i0 - 10);
            for (var k = i0 - 3; k >= backLimit; k--)
            {
                if (graph.Elided.Contains(k)) continue;
                var ins = instructions[k];
                if (elemLoadIdx < 0 && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                        MemorySize: MemorySize.UInt64, MemoryIndex: Register.None }
                    && ins.Op0Register.GetFullRegister() == elemKlassReg
                    && ins.MemoryDisplacement64 == (ulong)elementClassOffset
                    && IsNonFrameGpr64(ins.MemoryBase))
                {
                    elemLoadIdx = k;
                    arrKlassReg = ins.MemoryBase;
                    continue;
                }
                if (valKlassLoadIdx < 0 && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                        MemorySize: MemorySize.UInt64, MemoryIndex: Register.None, MemoryDisplacement64: 0 }
                    && ins.Op0Register.GetFullRegister() == valKlassReg
                    && IsNonFrameGpr64(ins.MemoryBase))
                {
                    valKlassLoadIdx = k;
                    valReg = ins.MemoryBase;
                    continue;
                }
                if (arrKlassReg != Register.None && arrKlassLoadIdx < 0
                    && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                        MemorySize: MemorySize.UInt64, MemoryIndex: Register.None, MemoryDisplacement64: 0 }
                    && ins.Op0Register.GetFullRegister() == arrKlassReg
                    && IsNonFrameGpr64(ins.MemoryBase))
                {
                    arrKlassLoadIdx = k;
                    arrReg = ins.MemoryBase;
                    continue;
                }
                if (elemLoadIdx >= 0 && valKlassLoadIdx >= 0 && arrKlassLoadIdx >= 0)
                    break;
            }
            if (elemLoadIdx < 0 || valKlassLoadIdx < 0 || arrKlassLoadIdx < 0)
                continue;
            var setupStart = Math.Min(elemLoadIdx, Math.Min(valKlassLoadIdx, arrKlassLoadIdx));
            if (arrReg == valReg) continue;

            // Optional preceding null skip: test valReg, valReg; je storeTarget.
            var nullSkipStart = setupStart;
            if (setupStart >= 2
                && instructions[setupStart - 1] is { Mnemonic: Mnemonic.Je } nullJe
                && nullJe.NearBranchTarget == storeVa
                && instructions[setupStart - 2] is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } nullTest
                && nullTest.Op0Register.GetFullRegister() == valReg
                && nullTest.Op1Register.GetFullRegister() == valReg)
            {
                nullSkipStart = setupStart - 2;
            }

            // Reject external incoming branches into the middle of the sequence.
            var internalBad = false;
            for (var k = i0; k <= i0 + 8; k++)
            {
                if (k > i0 && HasIncomingBranch(incoming, k)) { internalBad = true; break; }
            }
            if (internalBad) continue;

            // Forward slow-path proof: [mov rcx, valReg (or proven copy)]; call IsInst; test rax, rax; je throwTarget
            var p = slowIdx;
            if (p != i0 + 9) continue;
            var valRegs = new HashSet<Register> { valReg };
            for (var c = Math.Max(0, nullSkipStart - 8); c < i0; c++)
            {
                if (instructions[c] is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } mv)
                {
                    var dst = mv.Op0Register.GetFullRegister();
                    var src = mv.Op1Register.GetFullRegister();
                    if (valRegs.Contains(src)) valRegs.Add(dst);
                    else if (c < valKlassLoadIdx && dst == valReg)
                    {
                        valRegs.Clear();
                        valRegs.Add(valReg);
                    }
                    else if (c > valKlassLoadIdx && valRegs.Contains(dst)) valRegs.Remove(dst);
                }
            }
            if (p < storeIdx && instructions[p] is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } copyVal
                && copyVal.Op0Register.GetFullRegister() == Register.RCX
                && valRegs.Contains(copyVal.Op1Register.GetFullRegister()))
                p++;
            if (p + 2 >= instructions.Count || p + 2 >= storeIdx) continue;
            var callIns = instructions[p];
            if (callIns.FlowControl != FlowControl.Call
                || callIns.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                || callKind(callIns.NearBranchTarget) != Runtime.RuntimeHelperKind.IsInst)
                continue;
            var testRax = instructions[p + 1];
            var jeThrow = instructions[p + 2];
            if (testRax is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                || testRax.Op0Register.GetFullRegister() != Register.RAX
                || testRax.Op1Register.GetFullRegister() != Register.RAX
                || jeThrow.Mnemonic != Mnemonic.Je
                || !isTrapVa(jeThrow.NearBranchTarget))
                continue;
            var slowEnd = p + 2;

            // Any instructions between je throwTarget and storeTarget must be pure reloads (Mov only); keep them!
            var pureGap = true;
            for (var g = slowEnd + 1; g < storeIdx; g++)
            {
                if (instructions[g].Mnemonic != Mnemonic.Mov || instructions[g].Op0Kind != OpKind.Register)
                {
                    pureGap = false;
                    break;
                }
            }
            if (!pureGap) continue;

            // Prove storeTarget performs a store into arrReg (within 24 instructions, allowing bounds checks).
            var arrRegs = new HashSet<Register> { arrReg };
            var sawStore = false;
            var storeScanEnd = Math.Min(instructions.Count, storeIdx + 24);
            for (var s = storeIdx; s < storeScanEnd; s++)
            {
                if (graph.Elided.Contains(s)) continue;
                var x = instructions[s];
                if (x.FlowControl == FlowControl.Call)
                {
                    if (x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                        && callKind(x.NearBranchTarget) == Runtime.RuntimeHelperKind.ArrayElementStore
                        && arrRegs.Contains(Register.RCX))
                    {
                        sawStore = true;
                        break;
                    }
                    break;
                }
                if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Memory && x.Op1Kind == OpKind.Register
                    && x.SegmentPrefix == Register.None
                    && (arrRegs.Contains(x.MemoryBase.GetFullRegister())
                        || (x.MemoryIndex != Register.None && arrRegs.Contains(x.MemoryIndex.GetFullRegister()))))
                {
                    sawStore = true;
                    break;
                }
                if (x.Mnemonic == Mnemonic.Lea && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Memory
                    && arrRegs.Contains(x.MemoryBase.GetFullRegister()))
                {
                    arrRegs.Add(x.Op0Register.GetFullRegister());
                    continue;
                }
                if (x.FlowControl == FlowControl.ConditionalBranch)
                {
                    if (isTrapVa(x.NearBranchTarget)) continue;
                    break;
                }
                if (x.FlowControl != FlowControl.Next) break;
            }
            if (!sawStore) continue;

            // Safety: scratch regs written by the elided covariance check must be dead at storeTarget.
            var scratch = new HashSet<Register> { arrKlassReg, valKlassReg, elemKlassReg, depthReg, idxReg, hierReg };
            scratch.Remove(arrReg);
            scratch.Remove(valReg);
            // Also exclude any reg restored by pure gap reloads before storeTarget (or valReg itself).
            for (var g = slowEnd + 1; g < storeIdx; g++)
                scratch.Remove(instructions[g].Op0Register.GetFullRegister());
            if (!scratch.All(r => IsDeadAfter(instructions, graph.Elided, indexOfVa, factory, storeIdx, r,
                    callKillsVolatile: true, maxSteps: 256)))
                continue;

            // Elide only the covariance-check instructions (do NOT elide interleaved unrelated instructions
            // in the setup gap, and do NOT elide pure reloads in slowEnd+1..storeIdx-1).
            for (var k = nullSkipStart; k < setupStart; k++) graph.Elided.Add(k);
            graph.Elided.Add(arrKlassLoadIdx);
            graph.Elided.Add(valKlassLoadIdx);
            graph.Elided.Add(elemLoadIdx);
            for (var k = i0 - 2; k <= slowEnd; k++) graph.Elided.Add(k);
            ShapeCounters.Hit("stelem-covariance-elided-v112");
            recovered++;
            i0 = storeIdx;
        }
        return recovered;
    }
}
