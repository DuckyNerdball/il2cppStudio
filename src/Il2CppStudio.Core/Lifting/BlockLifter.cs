using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Per-instruction dispatch inside one basic block; returns true when the block was terminated.</summary>
public sealed class BlockLifter(
    BlockGraph graph, RegisterTracker regs, InstructionTranslators arith, BranchTranslator branch,
    CallDispatcher calls, ReturnEmitter returns, Func<NativeBlock, bool> isInitPath,
    LoadMaterializer? loads = null, Func<ulong, Runtime.RuntimeHelperKind>? helperKind = null,
    IReadOnlySet<NativeBlock>? inlineJoinBlocks = null,
    Dictionary<NativeBlock, Register>? knownZeroOnEntry = null)
{
    private const RflagsBits IntegerFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;

    public int Unsupported { get; private set; }

    /// <summary>Helper calls that cannot modify managed fields (no need to pin earlier loads).</summary>
    private bool IsPureHelperCall(in Instruction ins) =>
        ins.FlowControl == FlowControl.Call && helperKind is not null && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
        && helperKind(ins.NearBranchTarget) is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.MetadataInit
            or Runtime.RuntimeHelperKind.ObjectNew or Runtime.RuntimeHelperKind.ArrayNew or Runtime.RuntimeHelperKind.Box or Runtime.RuntimeHelperKind.Cast
            or Runtime.RuntimeHelperKind.Unbox or Runtime.RuntimeHelperKind.InterfaceLookup or Runtime.RuntimeHelperKind.ScopeCleanup;

    /// <summary>True when the call's result is null-tested right away (`test rax,rax`) — isinst rather than castclass.</summary>
    private bool NextTestsRax(NativeBlock block, int i)
    {
        for (var k = i + 1; k < Math.Min(graph.Instructions.Count, i + 4); k++)
        {
            var x = graph.Instructions[k];
            if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return true;
            if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return false;   // rax overwritten
        }
        return false;
    }

    public bool Lift(EmitContext ctx, NativeBlock block, NativeBlock? next, int depth = 0)
    {
        for (var i = block.Start; i < block.End; i++)
        {
            if (graph.Elided.Contains(i)) continue;
            var ins = graph.Instructions[i];
            if (branch.Observe(ins)) continue;
            if (loads is not null && LoadMaterializer.WritesMemory(ins) && !IsPureHelperCall(ins)) loads.BeforeMemoryWrite(ctx, block, i);

            switch (ins.FlowControl)
            {
                case FlowControl.Call or FlowControl.IndirectCall:
                    if (calls.Handle(ctx, ins, (r, _) => regs.Get(r), NextTestsRax(block, i))) return true;   // no-return helper emitted a throw
                    continue;
                case FlowControl.Return:
                    returns.Emit(ctx);
                    return true;
                case FlowControl.ConditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is { } t)
                    {
                        if (!t.IsTrap)
                        {
                            branch.BeforeSpill();
                            regs.SpillLiveOut(ctx, block);
                            branch.AfterSpill();
                        }
                        branch.EmitConditional(ctx, ins, t, next, isInitPath);
                        if (knownZeroOnEntry is not null && branch.ZeroTestRegister != Register.None && !t.IsTrap)
                        {
                            if (ins.Mnemonic == Mnemonic.Jne && next is { Predecessors.Count: 1 })
                                knownZeroOnEntry[next] = branch.ZeroTestRegister;
                            else if (ins.Mnemonic == Mnemonic.Je && t.Predecessors.Count == 1)
                                knownZeroOnEntry[t] = branch.ZeroTestRegister;
                        }
                    }
                    continue;
                case FlowControl.UnconditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is null && !graph.TryIndexOf(ins.NearBranchTarget, out _))
                    {
                        // Tail call (jmp to another function): call it, then return its result.
                        // On Win32, the caller's return address still occupies [esp], so stack args sit 4 bytes higher.
                        if (EmitTailCall(ctx, ins)) return true;
                        returns.Emit(ctx);
                        return true;
                    }
                    if (graph.BlockAt(ins.NearBranchTarget) is { } dup && !dup.IsTrap && depth < 2
                        && ((inlineJoinBlocks is not null && inlineJoinBlocks.Contains(dup))
                            || (dup.Predecessors.Count > 1 && dup.End - dup.Start <= 25
                                && dup.LiveIn.Any(r => r is not (Register.RSP or Register.RBP) && regs.TryGet(r, out var v) && !RegisterTracker.IsStorable(v)))))
                    {
                        var dupNext = graph.BlockAt(graph.Instructions[dup.End - 1].NextIP);
                        if (!Lift(ctx, dup, dupNext, depth + 1) && dupNext is { IsTrap: false })
                            ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, dupNext.Label);
                        return true;
                    }
                    regs.SpillLiveOut(ctx, block);
                    if (graph.BlockAt(ins.NearBranchTarget) is { } u && !u.IsTrap) ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, u.Label);
                    return true;
                case FlowControl.IndirectBranch when graph.JumpTables.TryGetValue(i, out var jt):
                {
                    regs.SpillLiveOut(ctx, block);
                    Expr.EmitAs(ctx, regs.Get(jt.IndexRegister), ctx.Module.CorLibTypeFactory.Int32);
                    var labels = jt.Targets.Select(va => graph.BlockAt(va)!.Label).ToArray();
                    ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Switch, labels);
                    var def = jt.DefaultTargetVa != 0 ? graph.BlockAt(jt.DefaultTargetVa) : null;
                    if (def is not null && !def.IsTrap)
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, def.Label);
                    else
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, labels[0]);
                    return true;
                }
                case FlowControl.IndirectBranch when ins.Op0Kind == OpKind.Memory && ins.MemoryIndex == Register.None:
                    // Tail call through a vtable / function pointer (jmp [rax+398h]); jump tables use jmp reg / [base+index*8].
                    if (EmitTailCall(ctx, ins)) return true;
                    returns.Emit(ctx);
                    return true;
                case FlowControl.Interrupt:
                    continue;   // int3 padding / after noreturn calls
            }

            var conditional = ins.ConditionCode != ConditionCode.None;
            if (conditional && ins.Mnemonic.ToString().StartsWith("Set", StringComparison.Ordinal)) { branch.EmitSet(ins); continue; }
            if (conditional && ins.Mnemonic.ToString().StartsWith("Cmov", StringComparison.Ordinal)) { branch.EmitCmov(ctx, ins); branch.OnRegisterWritten(ins.Op0Register); continue; }
            if (ins.Mnemonic == Mnemonic.Sbb && branch.EmitSbb(ctx, ins)) continue;
            if (arith.Translate(ctx, ins))
            {
                if ((ins.RflagsModified & IntegerFlags) != 0) branch.NoteResult(ins.OpCount > 0 && ins.Op0Kind == OpKind.Register ? ins.Op0Register : Register.None);
                else if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Register) branch.OnRegisterWritten(ins.Op0Register);
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Int3 or Mnemonic.Prefetchw or Mnemonic.Prefetcht0) continue;
            Unsupported++;
            ConversionLog.Record(ctx, $"unsupported instruction at 0x{ins.IP:X}: {ins}");
            if (ins.Op0Kind == OpKind.Register && ins.OpCount > 0) regs.Set(ins.Op0Register, new NativeExpr(ins.ToString()));
        }
        if (next is not null && !next.IsTrap && depth < 2 && inlineJoinBlocks is not null && inlineJoinBlocks.Contains(next))
        {
            var afterNext = graph.BlockAt(graph.Instructions[next.End - 1].NextIP);
            if (!Lift(ctx, next, afterNext, depth + 1) && afterNext is { IsTrap: false })
                ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, afterNext.Label);
            return true;
        }
        regs.SpillLiveOut(ctx, block);
        return false;
    }

    private bool EmitTailCall(EmitContext ctx, in Instruction ins)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win32)
            return calls.Handle(ctx, ins, (r, _) => regs.Get(r));
        regs.RspDelta -= 4;
        try { return calls.Handle(ctx, ins, (r, _) => regs.Get(r)); }
        finally { regs.RspDelta += 4; }
    }
}
