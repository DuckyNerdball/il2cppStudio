using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Post-lift repair: anchor dangling branch/switch/handler labels instead of
/// discarding the whole body. A label dangles when it references no instruction
/// in its body — typically a conditional branch or switch case targeting a join
/// block that was inlined into its other predecessors and therefore never got a
/// Nop anchor. Pointing such edges at an explicit terminal
/// (<c>nop; ldnull; throw</c>) keeps 99% of the lifted body instead of
/// quarantining the entire method, and the broken edge shows up in decompiled
/// C# as a plain <c>throw null;</c>.
/// </summary>
public static class LiftedBodyRepair
{
    /// <summary>Anchors every dangling label to a terminal throw. Returns the repair count.</summary>
    public static int AnchorDanglingLabels(CilMethodBody body)
    {
        var owned = new HashSet<CilInstruction>(body.Instructions);
        // Labels with no instruction compare equal to each other (both have offset 0), so a value-equality
        // set would collapse them and leave all but one dangling. Track the label instances themselves.
        var dangling = new HashSet<CilInstructionLabel>(ReferenceEqualityComparer.Instance);
        foreach (var ins in body.Instructions)
        {
            switch (ins.Operand)
            {
                case CilInstructionLabel single:
                    if (!IsOwned(single, owned)) dangling.Add(single);
                    break;
                case IList<ICilLabel> cases:
                    foreach (var l in cases)
                        if (l is CilInstructionLabel il && !IsOwned(il, owned)) dangling.Add(il);
                    break;
                case IList<CilInstructionLabel> cases:
                    foreach (var l in cases)
                        if (!IsOwned(l, owned)) dangling.Add(l);
                    break;
            }
        }
        foreach (var h in body.ExceptionHandlers)
        {
            // Handler boundaries are ICilLabel; only instruction labels can be judged pre-write.
            if (h.TryStart is CilInstructionLabel l1 && !IsOwned(l1, owned)) dangling.Add(l1);
            if (h.TryEnd is CilInstructionLabel l2 && !IsOwned(l2, owned)) dangling.Add(l2);
            if (h.HandlerStart is CilInstructionLabel l3 && !IsOwned(l3, owned)) dangling.Add(l3);
            if (h.HandlerEnd is CilInstructionLabel l4 && !IsOwned(l4, owned)) dangling.Add(l4);
            if (h.FilterStart is CilInstructionLabel l5 && !IsOwned(l5, owned)) dangling.Add(l5);
        }
        if (dangling.Count == 0) return 0;
        var anchor = body.Instructions.Add(CilOpCodes.Nop);
        body.Instructions.Add(CilOpCodes.Ldnull);
        body.Instructions.Add(CilOpCodes.Throw);
        foreach (var l in dangling) l.Instruction = anchor;
        return dangling.Count;
    }

    /// <summary>
    /// A conversion operator is exported with a by-value operand (C# has no by-ref conversion operators), but IL2CPP
    /// passes that operand by reference, so the lifted call still takes the address of a temporary. Against the
    /// by-value signature the address is meaningless and ILSpy prints it as <c>(T)(&amp;expr)</c>, which is not C#.
    /// Loading the operand itself keeps the call well-typed.
    /// </summary>
    public static int DropByRefConversionOperandAddresses(CilMethodBody body)
    {
        var repaired = 0;
        for (var i = 1; i < body.Instructions.Count; i++)
        {
            var call = body.Instructions[i];
            if (call.OpCode.Code is not (CilCode.Call or CilCode.Callvirt)) continue;
            if (call.Operand is not IMethodDescriptor method
                || (method.Name != "op_Implicit" && method.Name != "op_Explicit")) continue;
            if (method.Signature is not { ParameterTypes.Count: 1 } sig || sig.ParameterTypes[0] is ByReferenceTypeSignature)
                continue;
            var operand = body.Instructions[i - 1];
            switch (operand.OpCode.Code)
            {
                case CilCode.Ldloca:
                case CilCode.Ldloca_S:
                    operand.OpCode = CilOpCodes.Ldloc;
                    break;
                case CilCode.Ldarga:
                case CilCode.Ldarga_S:
                    operand.OpCode = CilOpCodes.Ldarg;
                    break;
                case CilCode.Ldflda:
                    operand.OpCode = CilOpCodes.Ldfld;
                    break;
                default:
                    continue;
            }
            repaired++;
        }
        return repaired;
    }

    /// <summary>
    /// Replaces dead <c>ldstr "stack[...]"; call NativeIntrinsics::Asm; stloc V</c> sequences
    /// with <c>nop</c> when <c>V</c> has zero reachable reads (or address-takes) along any CFG path
    /// after the store (including exception handlers covering reachable instructions). Live reads
    /// are always preserved verbatim.
    /// </summary>
    public static int DropDeadStackReadSpills(CilMethodBody body)
    {
        var ins = body.Instructions;
        if (ins.Count < 3) return 0;

        var indexOf = new Dictionary<CilInstruction, int>(ins.Count, ReferenceEqualityComparer.Instance);
        for (var i = 0; i < ins.Count; i++) indexOf[ins[i]] = i;

        var targets = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance);
        void MarkTarget(ICilLabel? label)
        {
            if (label is CilInstructionLabel { Instruction: { } t }) targets.Add(t);
        }
        foreach (var x in ins)
        {
            switch (x.Operand)
            {
                case CilInstructionLabel single:
                    MarkTarget(single);
                    break;
                case IList<ICilLabel> cases:
                    foreach (var l in cases) MarkTarget(l);
                    break;
                case IList<CilInstructionLabel> cases:
                    foreach (var l in cases) MarkTarget(l);
                    break;
            }
        }
        var handlers = new List<(int TryStart, int TryEnd, int HandlerStart)>(body.ExceptionHandlers.Count);
        foreach (var h in body.ExceptionHandlers)
        {
            MarkTarget(h.TryStart);
            MarkTarget(h.TryEnd);
            MarkTarget(h.HandlerStart);
            MarkTarget(h.HandlerEnd);
            MarkTarget(h.FilterStart);
            if (h.TryStart is CilInstructionLabel { Instruction: { } ts } && indexOf.TryGetValue(ts, out var tsIdx)
                && h.TryEnd is CilInstructionLabel { Instruction: { } te } && indexOf.TryGetValue(te, out var teIdx)
                && h.HandlerStart is CilInstructionLabel { Instruction: { } hs } && indexOf.TryGetValue(hs, out var hsIdx))
            {
                handlers.Add((tsIdx, teIdx, hsIdx));
            }
        }

        var dropped = 0;
        for (var i = 0; i + 2 < ins.Count; i++)
        {
            if (ins[i].OpCode.Code != CilCode.Ldstr
                || ins[i].Operand is not string s
                || !s.StartsWith("stack[", StringComparison.Ordinal))
                continue;
            if (targets.Contains(ins[i + 1]) || targets.Contains(ins[i + 2]))
                continue;
            if (ins[i + 1].OpCode.Code != CilCode.Call
                || ins[i + 1].Operand is not IMethodDescriptor callee
                || callee.Name != "Asm"
                || callee.DeclaringType?.FullName != "Il2CppStudio.Native.NativeIntrinsics")
                continue;
            if (!TryGetLocalAccess(body, ins[i + 2], out var targetLocal, out var isWrite) || !isWrite || targetLocal is null)
                continue;

            if (HasReachableLocalRead(body, indexOf, handlers, i + 3, targetLocal))
                continue;

            ins[i].OpCode = CilOpCodes.Nop;
            ins[i].Operand = null;
            ins[i + 1].OpCode = CilOpCodes.Nop;
            ins[i + 1].Operand = null;
            ins[i + 2].OpCode = CilOpCodes.Nop;
            ins[i + 2].Operand = null;
            dropped++;
        }
        return dropped;
    }

    private static bool HasReachableLocalRead(
        CilMethodBody body,
        Dictionary<CilInstruction, int> indexOf,
        List<(int TryStart, int TryEnd, int HandlerStart)> handlers,
        int startIndex,
        CilLocalVariable targetLocal)
    {
        var ins = body.Instructions;
        if (startIndex >= ins.Count) return false;
        var visited = new HashSet<int>();
        var stack = new Stack<int>();
        stack.Push(startIndex);
        while (stack.TryPop(out var idx))
        {
            if (idx < 0 || idx >= ins.Count || !visited.Add(idx)) continue;
            var x = ins[idx];
            if (TryGetLocalAccess(body, x, out var loc, out var isWrite) && ReferenceEquals(loc, targetLocal))
            {
                if (!isWrite) return true;
                continue; // unconditional overwrite kills targetLocal on this path
            }
            for (var hi = 0; hi < handlers.Count; hi++)
            {
                var (ts, te, hs) = handlers[hi];
                if (idx >= ts && idx < te) stack.Push(hs);
            }
            var code = x.OpCode.Code;
            if (code is CilCode.Ret or CilCode.Throw or CilCode.Rethrow or CilCode.Endfinally or CilCode.Endfilter or CilCode.Jmp)
                continue;
            switch (x.Operand)
            {
                case CilInstructionLabel { Instruction: { } t } when indexOf.TryGetValue(t, out var tIdx):
                    stack.Push(tIdx);
                    break;
                case IList<ICilLabel> cases:
                    foreach (var l in cases)
                        if (l is CilInstructionLabel { Instruction: { } ct } && indexOf.TryGetValue(ct, out var ctIdx))
                            stack.Push(ctIdx);
                    break;
                case IList<CilInstructionLabel> cases:
                    foreach (var l in cases)
                        if (l.Instruction is { } ct && indexOf.TryGetValue(ct, out var ctIdx))
                            stack.Push(ctIdx);
                    break;
            }
            if (code is not (CilCode.Br or CilCode.Br_S or CilCode.Leave or CilCode.Leave_S))
                stack.Push(idx + 1);
        }
        return false;
    }

    private static bool TryGetLocalAccess(CilMethodBody body, CilInstruction ins, out CilLocalVariable? local, out bool isWrite)
    {
        local = null;
        isWrite = false;
        switch (ins.OpCode.Code)
        {
            case CilCode.Stloc or CilCode.Stloc_S:
                local = ins.Operand as CilLocalVariable;
                isWrite = local is not null;
                return isWrite;
            case CilCode.Stloc_0: local = LocalAt(body, 0); isWrite = local is not null; return isWrite;
            case CilCode.Stloc_1: local = LocalAt(body, 1); isWrite = local is not null; return isWrite;
            case CilCode.Stloc_2: local = LocalAt(body, 2); isWrite = local is not null; return isWrite;
            case CilCode.Stloc_3: local = LocalAt(body, 3); isWrite = local is not null; return isWrite;
            case CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloca or CilCode.Ldloca_S:
                local = ins.Operand as CilLocalVariable;
                return local is not null;
            case CilCode.Ldloc_0: local = LocalAt(body, 0); return local is not null;
            case CilCode.Ldloc_1: local = LocalAt(body, 1); return local is not null;
            case CilCode.Ldloc_2: local = LocalAt(body, 2); return local is not null;
            case CilCode.Ldloc_3: local = LocalAt(body, 3); return local is not null;
            default:
                return false;
        }

        static CilLocalVariable? LocalAt(CilMethodBody b, int i) =>
            (uint)i < (uint)b.LocalVariables.Count ? b.LocalVariables[i] : null;
    }

    private static bool IsOwned(CilInstructionLabel? label, HashSet<CilInstruction> owned) =>
        label?.Instruction is { } target && owned.Contains(target);
}
