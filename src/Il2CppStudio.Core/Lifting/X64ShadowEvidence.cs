using Iced.Intel;
using Il2CppStudio.Core.Evidence;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Batch 0-2 x64 fact production for the shared evidence layer (batch 3
/// helper facts are stated by the runtime-helper classification). This
/// decoder states facts only — values, places, calls, guards, regions — and
/// decides no managed meaning: place binding, call identity and guard elision are
/// predicted from the facts by <see cref="EvidenceResolver"/> and counted
/// against the current path by <see cref="EvidenceDiffer"/>. Nothing here
/// feeds emission.
/// </summary>
public static class X64ShadowEvidence
{
    /// <summary>
    /// Builds the fact graph for one disassembled body. Region extents arrive
    /// as instruction-index ranges from unwind data; ledger proof-rule entries
    /// become proof obligations so elision accounting is visible in the same
    /// vocabulary the resolver uses.
    /// </summary>
    public static EvidenceGraph Build(
        IReadOnlyList<Instruction> instructions,
        IReadOnlyList<(RegionKind Kind, int Start, int End)>? regions = null,
        MethodLedger? ledger = null,
        IReadOnlyList<Register>? argumentRegisters = null)
    {
        var graph = new EvidenceGraph();
        var registerValues = new Dictionary<Register, int>();
        // Entry values: the ABI's integer argument registers (Win64 order
        // unless the caller states another ABI's) plus the frame/stack
        // pointers. Without these, every place based on a parameter would
        // decline for a missing base that the decoder actually knows, and
        // call argument positions would state no proven values.
        argumentRegisters ??= [Register.RCX, Register.RDX, Register.R8, Register.R9];
        foreach (var register in argumentRegisters
                     .Concat([Register.RBP, Register.RSP]).Distinct())
        {
            var parameter = graph.AddValue(new FactProvenance(0,
                instructions.Count > 0 ? instructions[0].IP : 0),
                8, ValueDefinitionKind.Parameter);
            registerValues[register] = parameter.Id;
        }

        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            var provenance = new FactProvenance(i, ins.IP);

            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                var result = graph.AddValue(provenance, 8, ValueDefinitionKind.CallResult);
                // Batch 2 call shape: state the dispatch shape, slot offset
                // and proven base/index/target values, plus argument values
                // by ABI position (-1 where unproven); binding that shape
                // to a managed identity is the shadow resolver's
                // (declining) prediction, not a decoder decision.
                var target = ClassifyCallTarget(ins, registerValues);
                var arguments = new int[argumentRegisters.Count];
                for (var position = 0; position < arguments.Length; position++)
                    arguments[position] = ProvenValue(registerValues,
                        argumentRegisters[position]) ?? -1;
                graph.AddCall(provenance, target.Kind, target.Address,
                    argumentValueIds: arguments, resultValueId: result.Id,
                    slotOffset: target.SlotOffset, baseValueId: target.BaseValueId,
                    indexValueId: target.IndexValueId, targetValueId: target.TargetValueId);
                // Caller-saved registers are clobbered; callee-saved values
                // stay proven. RDI/RSI are callee-saved only when they are
                // not argument registers of the stated ABI.
                foreach (var register in registerValues.Keys
                             .Where(r => r is not (Register.RBX or Register.RBP
                                 or Register.RSP or Register.R12 or Register.R13
                                 or Register.R14 or Register.R15)
                                 && !(r is Register.RDI or Register.RSI
                                      && !argumentRegisters.Contains(r)))
                             .ToList())
                    registerValues.Remove(register);
                registerValues[Register.RAX] = result.Id;
                continue;
            }

            if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                graph.AddGuard(provenance, ClassifyGuard(instructions, i),
                    BranchWhenTrue(ins.Mnemonic), ins.NearBranchTarget);
                continue;
            }

            AddPlaceFacts(graph, ins, provenance, registerValues);
            AddValueFact(graph, ins, provenance, registerValues);
        }

        if (regions is not null)
        {
            foreach (var (kind, start, end) in regions)
            {
                var clampedStart = Math.Clamp(start, 0, Math.Max(0, instructions.Count - 1));
                var address = instructions.Count > 0 ? instructions[clampedStart].IP : 0;
                graph.AddRegion(new FactProvenance(clampedStart, address), kind,
                    clampedStart, Math.Clamp(end, clampedStart, instructions.Count));
            }
        }

        if (ledger is not null)
        {
            foreach (var entry in ledger.Entries)
            {
                if (entry.ProofRuleId is null) continue;
                graph.AddObligation(new ProofObligation(
                    $"ledger:{entry.ProofRuleId}",
                    new FactProvenance(0, instructions.Count > 0 ? instructions[0].IP : 0),
                    [$"instructions:{entry.Instructions}"],
                    []));
            }
        }

        return graph;
    }

    private readonly record struct CallTargetShape(
        CallTargetEvidenceKind Kind, ulong? Address = null, long? SlotOffset = null,
        int? BaseValueId = null, int? IndexValueId = null, int? TargetValueId = null);

    private static int? ProvenValue(Dictionary<Register, int> registerValues, Register register) =>
        registerValues.TryGetValue(register, out var valueId)
        || registerValues.TryGetValue(register.GetFullRegister(), out valueId)
            ? valueId : null;

    private static CallTargetShape ClassifyCallTarget(
        Instruction ins, Dictionary<Register, int> registerValues)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
            return new CallTargetShape(CallTargetEvidenceKind.DirectAddress, ins.NearBranchTarget);
        if (ins.Op0Kind == OpKind.Register)
            return new CallTargetShape(CallTargetEvidenceKind.Indirect,
                TargetValueId: ProvenValue(registerValues, ins.Op0Register));
        if (ins.Op0Kind != OpKind.Memory)
            return new CallTargetShape(CallTargetEvidenceKind.Unknown);
        if (ins.IsIPRelativeMemoryOperand)
            return new CallTargetShape(CallTargetEvidenceKind.GlobalSlot,
                ins.IPRelativeMemoryAddress);
        var offset = (long)ins.MemoryDisplacement64;
        if (ins.MemoryIndex != Register.None)
            return new CallTargetShape(CallTargetEvidenceKind.IndexedSlot,
                SlotOffset: offset,
                BaseValueId: ins.MemoryBase == Register.None
                    ? null : ProvenValue(registerValues, ins.MemoryBase),
                IndexValueId: ProvenValue(registerValues, ins.MemoryIndex));
        if (ins.MemoryBase is Register.RSP or Register.RBP or Register.ESP or Register.EBP)
            return new CallTargetShape(CallTargetEvidenceKind.FrameSlot, SlotOffset: offset);
        if (ins.MemoryBase != Register.None)
            // A slot load through a value base at a fixed offset is the
            // vtable/interface/delegate dispatch shape; which of those it
            // is needs receiver identity, so the decoder states the weaker
            // fact with the offset and proven base.
            return new CallTargetShape(CallTargetEvidenceKind.VTableSlot,
                SlotOffset: offset,
                BaseValueId: ProvenValue(registerValues, ins.MemoryBase));
        return new CallTargetShape(CallTargetEvidenceKind.GlobalSlot,
            ins.MemoryDisplacement64);
    }

    private static GuardCompareKind ClassifyGuard(IReadOnlyList<Instruction> instructions, int branchIndex)
    {
        for (var i = branchIndex - 1; i >= 0 && i >= branchIndex - 3; i--)
        {
            var ins = instructions[i];
            if (ins.Mnemonic == Mnemonic.Test
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register)
                return GuardCompareKind.NullTest;
            if (ins.Mnemonic == Mnemonic.Cmp)
            {
                if (ins.Op0Kind == OpKind.Memory && ins.MemorySize == MemorySize.UInt8)
                    return GuardCompareKind.InitFlagTest;
                if (ins.Op0Kind == OpKind.Memory && ins.MemoryDisplacement64 == 0
                    && ins.MemoryBase != Register.None)
                    return GuardCompareKind.KlassCompare;
                if (ins.Op1Kind == OpKind.Memory && ins.MemoryDisplacement64 == 0
                    && ins.MemoryBase != Register.None)
                    return GuardCompareKind.KlassCompare;
                return GuardCompareKind.ValueCompare;
            }
            if (ins.Mnemonic is Mnemonic.Test)
                return GuardCompareKind.ValueCompare;
        }
        return GuardCompareKind.Unknown;
    }

    private static bool BranchWhenTrue(Mnemonic mnemonic) => mnemonic is
        Mnemonic.Je or Mnemonic.Ja or Mnemonic.Jae or Mnemonic.Jb or Mnemonic.Jbe
        or Mnemonic.Jg or Mnemonic.Jge or Mnemonic.Jl or Mnemonic.Jle
        or Mnemonic.Jo or Mnemonic.Jp or Mnemonic.Js;

    private static void AddPlaceFacts(
        EvidenceGraph graph, Instruction ins, FactProvenance provenance,
        Dictionary<Register, int> registerValues)
    {
        for (var operand = 0; operand < ins.OpCount; operand++)
        {
            if (ins.GetOpKind(operand) != OpKind.Memory) continue;
            var access = ins.Mnemonic == Mnemonic.Lea
                ? PlaceAccessKind.AddressOf
                : operand == 0 && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push)
                    ? ins.Mnemonic == Mnemonic.Mov
                        ? PlaceAccessKind.Store
                        : PlaceAccessKind.ReadModifyWrite
                    : PlaceAccessKind.Load;
            int? baseValueId = null;
            ulong? absolute = null;
            // Batch 1 place shape: state what the decoder proves about the
            // base and index; binding that shape to a member, element or
            // global is the shadow resolver's (declining) prediction, not
            // a decoder decision.
            var baseKind = PlaceBaseKind.Unknown;
            if (ins.IsIPRelativeMemoryOperand)
            {
                baseKind = PlaceBaseKind.InstructionPointer;
                absolute = ins.IPRelativeMemoryAddress;
            }
            else if (ins.MemoryBase != Register.None)
            {
                baseKind = ins.MemoryBase is Register.RSP or Register.RBP
                    or Register.ESP or Register.EBP
                    ? PlaceBaseKind.Frame
                    : PlaceBaseKind.Value;
                if (registerValues.TryGetValue(ins.MemoryBase, out var valueId)
                    || registerValues.TryGetValue(ins.MemoryBase.GetFullRegister(), out valueId))
                    baseValueId = valueId;
            }
            else if (ins.MemoryIndex == Register.None)
            {
                baseKind = PlaceBaseKind.Absolute;
                absolute = ins.MemoryDisplacement64;
            }
            int? indexValueId = null;
            if (ins.MemoryIndex != Register.None
                && (registerValues.TryGetValue(ins.MemoryIndex, out var indexId)
                    || registerValues.TryGetValue(ins.MemoryIndex.GetFullRegister(), out indexId)))
                indexValueId = indexId;
            // An address-of place has no memory width in the encoding; the
            // width it states is the address width it produces.
            var width = ins.MemorySize.GetSize();
            if (width == 0 && access == PlaceAccessKind.AddressOf)
                width = ins.Op0Kind == OpKind.Register
                    ? RegisterWidthBytes(ins.Op0Register) : 8;
            graph.AddPlace(provenance, baseValueId, (long)ins.MemoryDisplacement64,
                width, access, absolute,
                signExtended: ins.Mnemonic is Mnemonic.Movsx or Mnemonic.Movsxd,
                zeroExtended: ins.Mnemonic == Mnemonic.Movzx,
                baseKind: baseKind,
                indexValueId: indexValueId,
                indexScale: ins.MemoryIndex == Register.None ? 1 : ins.MemoryIndexScale,
                hasIndex: ins.MemoryIndex != Register.None);
            // One memory operand per x64 instruction in practice; the first
            // stated place is the fact, further operands would double-count.
            break;
        }
    }

    private static void AddValueFact(
        EvidenceGraph graph, Instruction ins, FactProvenance provenance,
        Dictionary<Register, int> registerValues)
    {
        if (ins.OpCount == 0 || ins.Op0Kind != OpKind.Register) return;
        if (ins.Mnemonic is Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push or Mnemonic.Jmp)
            return;
        var definition = ins.OpCount > 1
            ? ins.Op1Kind switch
            {
                OpKind.Memory => ValueDefinitionKind.Load,
                OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32
                    or OpKind.Immediate64 or OpKind.Immediate8to16
                    or OpKind.Immediate8to32 or OpKind.Immediate8to64
                    or OpKind.Immediate32to64 => ValueDefinitionKind.Constant,
                _ => ValueDefinitionKind.Arithmetic,
            }
            : ValueDefinitionKind.Arithmetic;
        var value = graph.AddValue(provenance, RegisterWidthBytes(ins.Op0Register), definition,
            constant: definition == ValueDefinitionKind.Constant ? ins.Immediate64 : null);
        registerValues[ins.Op0Register] = value.Id;
        // A 32-bit write zero-extends into the 64-bit register; keep the
        // wider name pointing at the same proven value.
        var full = ins.Op0Register.GetFullRegister();
        if (full != ins.Op0Register && RegisterWidthBytes(ins.Op0Register) == 4)
            registerValues[full] = value.Id;
    }

    private static int RegisterWidthBytes(Register register)
    {
        if (register.IsGPR8() || register is Register.AH or Register.CH or Register.DH or Register.BH) return 1;
        if (register.IsGPR16()) return 2;
        if (register.IsGPR32()) return 4;
        if (register.IsGPR64()) return 8;
        if (register.IsXMM()) return 16;
        if (register.IsYMM()) return 32;
        if (register.IsZMM()) return 64;
        return 8;
    }
}
