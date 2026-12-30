using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Recovers MSVC Win32 strength-reduced <c>foreach</c> / <c>for</c> array-read loops into
/// indexed <see cref="ArrayElementExpr"/> accesses. Matches only proven single-entry loops
/// initialized from <c>lea cursorReg, [arr + 0x10]</c> for 4-byte-element <c>T[]</c> arrays,
/// with optional single frame-slot spill/reload, a single <c>add cursorReg, 4</c> step, and
/// zero mutations through the cursor or its spill slot.
/// </summary>
internal sealed class Win32ArrayCursorRecovery(BlockGraph graph, RegisterTracker regs, MemoryResolver mem)
{
    private const int MaxPreheaderTail = 8;
    private const int MaxLoopInstructions = 96;

    internal sealed record Cursor(LocalExpr Array, LocalExpr Index, TypeSignature ElemType);

    private readonly Dictionary<ulong, Cursor> _reads = [];
    private readonly Dictionary<ulong, Cursor> _increments = [];
    private readonly HashSet<ulong> _spills = [];
    private readonly HashSet<ulong> _reloads = [];
    private readonly HashSet<ulong> _rejectedSeeds = [];

    /// <summary>
    /// Handles a proven cursor seed (<c>lea cursor, [arr + 0x10]</c>), spill (<c>mov [ebp+d], cursor</c>),
    /// reload (<c>mov cursor, [ebp+d]</c>), or increment (<c>add cursor, 4</c>).
    /// </summary>
    internal bool TryIntercept(EmitContext ctx, in Instruction ins)
    {
        if (mem.PointerSize != 4) return false;

        if (_spills.Contains(ins.IP))
            return true;

        if (_reloads.Contains(ins.IP))
        {
            if (ins.Op0Kind == OpKind.Register) regs.Clobber(ins.Op0Register);
            return true;
        }

        if (_increments.TryGetValue(ins.IP, out var inc))
        {
            inc.Index.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Add);
            ctx.IL.Add(CilOpCodes.Stloc, inc.Index.Local);
            if (ins.Op0Kind == OpKind.Register) regs.Clobber(ins.Op0Register);
            return true;
        }

        if (ins.Mnemonic != Mnemonic.Lea || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Memory
            || ins.MemoryIndex != Register.None || ins.SegmentPrefix != Register.None
            || unchecked((long)ins.MemoryDisplacement32) != mem.ArrayDataOffset
            || ins.MemoryBase is Register.None or Register.ESP or Register.EBP
            || _rejectedSeeds.Contains(ins.IP))
            return false;

        var arrExpr = regs.Get(ins.MemoryBase);
        if (arrExpr.Type is not SzArrayTypeSignature arrType || mem.ValueSize(arrType.BaseType) != 4)
            return false;

        if (ProveReadLoop(ins) is not { } loop)
        {
            _rejectedSeeds.Add(ins.IP);
            return false;
        }

        var arrayLocal = new LocalExpr(regs.NewLocal(arrType));
        var indexLocal = new LocalExpr(regs.NewLocal(ctx.Module.CorLibTypeFactory.Int32));
        var cursor = new Cursor(arrayLocal, indexLocal, arrType.BaseType);

        foreach (var r in loop.Reads) _reads[r] = cursor;
        _increments[loop.Increment] = cursor;
        foreach (var s in loop.Spills) _spills.Add(s);
        foreach (var rl in loop.Reloads) _reloads.Add(rl);

        arrExpr.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Stloc, arrayLocal.Local);
        ctx.IL.Add(CilOpCodes.Ldc_I4_0);
        ctx.IL.Add(CilOpCodes.Stloc, indexLocal.Local);
        regs.Clobber(ins.Op0Register);
        return true;
    }

    internal bool TryRead(in Instruction ins, out Expr result)
    {
        if (mem.PointerSize == 4 && _reads.TryGetValue(ins.IP, out var cursor))
        {
            result = new ArrayElementExpr(cursor.Array, cursor.Index, cursor.ElemType);
            return true;
        }
        result = null!;
        return false;
    }

    private sealed record ProvenLoop(
        List<ulong> Reads,
        ulong Increment,
        List<ulong> Spills,
        List<ulong> Reloads);

    private ProvenLoop? ProveReadLoop(in Instruction seed)
    {
        if (graph.HasUnresolvedIndirectBranch || !graph.TryIndexOf(seed.IP, out var seedIndex))
            return null;

        var instructions = graph.Instructions;
        var cursorReg = BlockGraph.Normalize(seed.Op0Register);

        // Locate the loop header within a short preheader tail.
        // The spill `mov [ebp+disp], cursorReg` may sit right at the header itself (MSVC pattern).
        var headerIndex = seedIndex + 1;
        for (; headerIndex < instructions.Count && headerIndex - seedIndex <= MaxPreheaderTail; headerIndex++)
        {
            if (graph.BlockAt(instructions[headerIndex].IP) is not null) break;
        }
        if (headerIndex >= instructions.Count || headerIndex - seedIndex > MaxPreheaderTail
            || graph.BlockAt(instructions[headerIndex].IP) is not { Predecessors.Count: 2 } header)
            return null;

        var preheader = header.Predecessors.SingleOrDefault(b => b.Start <= seedIndex && b.End == headerIndex);
        if (preheader is null)
            return null;
        if (preheader.Successors.Any(s => s != header && !graph.IsTrapTargetVa(s.Va)))
            return null;
        var latch = header.Predecessors[0] == preheader ? header.Predecessors[1] : header.Predecessors[0];
        if (latch.Start < headerIndex || latch.End - headerIndex > MaxLoopInstructions)
            return null;

        var branchIndex = latch.End - 1;
        while (branchIndex > latch.Start && graph.Elided.Contains(branchIndex)) branchIndex--;
        if (branchIndex <= latch.Start) return null;
        var backBranch = instructions[branchIndex];
        if (backBranch.FlowControl is not (FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            || backBranch.NearBranchTarget != header.Va)
            return null;

        // Require the loop to stay self-contained for our cursor register.
        for (var start = headerIndex; start < latch.End;)
        {
            if (graph.BlockAt(instructions[start].IP) is not { } block || block.End > latch.End)
                return null;
            if (block.Predecessors.Any(pred => (pred.Start < headerIndex || pred.Start >= latch.End)
                    && !(block == header && pred == preheader)))
                return null;
            start = block.End;
        }

        // Check for optional frame-slot spill in preheader tail or at header start.
        var spills = new List<ulong>();
        var reloads = new List<ulong>();
        var reads = new List<ulong>();
        int? spillDisp = null;
        Register spillBase = Register.None;
        var activeReg = cursorReg;
        var incrementIndex = -1;

        var scanStart = seedIndex + 1;
        for (var idx = scanStart; idx < latch.End; idx++)
        {
            if (graph.Elided.Contains(idx)) continue;
            var ins = instructions[idx];
            if (ins.Mnemonic == Mnemonic.Nop) continue;

            // Optional spill store: mov [ebp+disp], cursorReg
            if (idx <= headerIndex + 1 && spillDisp is null
                && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op1Register) == cursorReg
                && ins.MemoryBase is Register.EBP or Register.ESP && ins.MemoryIndex == Register.None
                && ins.SegmentPrefix == Register.None && ins.MemorySize == MemorySize.UInt32)
            {
                spillBase = ins.MemoryBase;
                spillDisp = unchecked((int)ins.MemoryDisplacement32);
                spills.Add(ins.IP);
                continue;
            }

            // Inside loop body/latch: check accesses to the spill slot.
            if (spillDisp is { } sd)
            {
                var touchesSpill = (ins.Op0Kind == OpKind.Memory && ins.MemoryBase == spillBase
                        && ins.MemoryIndex == Register.None && unchecked((int)ins.MemoryDisplacement32) == sd)
                    || (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Memory && ins.MemoryBase == spillBase
                        && ins.MemoryIndex == Register.None && unchecked((int)ins.MemoryDisplacement32) == sd);
                if (touchesSpill)
                {
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase == spillBase && ins.MemoryIndex == Register.None
                        && unchecked((int)ins.MemoryDisplacement32) == sd
                        && ins.MemorySize == MemorySize.UInt32
                        && incrementIndex < 0)
                    {
                        activeReg = BlockGraph.Normalize(ins.Op0Register);
                        reloads.Add(ins.IP);
                        continue;
                    }
                    // Preheader-spilled cursor: MSVC updates [ebp+disp] in the latch right after `add cursorReg, 4`.
                    if (incrementIndex >= 0 && idx >= latch.Start
                        && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                        && BlockGraph.Normalize(ins.Op1Register) == activeReg
                        && ins.MemoryBase == spillBase && ins.MemoryIndex == Register.None
                        && unchecked((int)ins.MemoryDisplacement32) == sd
                        && ins.MemorySize == MemorySize.UInt32
                        && spills.Count == 1 && spills[0] < instructions[headerIndex].IP)
                    {
                        spills.Add(ins.IP);
                        continue;
                    }
                    return null;
                }
            }

            // Look for the single `add cursorReg, 4` increment in the latch.
            if (ins.Mnemonic == Mnemonic.Add && ins.Op0Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op0Register) == activeReg
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                && ins.GetImmediate(1) == 4)
            {
                if (incrementIndex >= 0 || idx < latch.Start) return null;
                incrementIndex = idx;
                continue;
            }

            // Look for 4-byte reads through [activeReg] (disp 0, no index), including `push [activeReg]`.
            var isPushRead = ins.OpCount == 1 && ins.Mnemonic == Mnemonic.Push
                && ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase != Register.None
                && BlockGraph.Normalize(ins.MemoryBase) == activeReg
                && ins.MemoryIndex == Register.None && ins.SegmentPrefix == Register.None
                && ins.MemoryDisplacement32 == 0
                && ins.MemorySize == MemorySize.UInt32;
            var isLoadRead = ins.OpCount >= 2 && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase != Register.None
                && BlockGraph.Normalize(ins.MemoryBase) == activeReg
                && ins.MemoryIndex == Register.None && ins.SegmentPrefix == Register.None
                && ins.MemoryDisplacement32 == 0
                && ins.MemorySize is MemorySize.UInt32 or MemorySize.Int32 or MemorySize.Float32
                && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movss or Mnemonic.Fld
                    or Mnemonic.Comiss or Mnemonic.Ucomiss
                    or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss;
            if (isPushRead || isLoadRead)
            {
                if (incrementIndex >= 0) return null;
                reads.Add(ins.IP);
                // If this instruction also overwrote activeReg (e.g. `mov eax, [eax]`), activeReg is no longer live cursor.
                if (isLoadRead && ins.Op0Kind == OpKind.Register && BlockGraph.Normalize(ins.Op0Register) == activeReg)
                {
                    if (spillDisp is null) return null;
                    activeReg = Register.None;
                }
                continue;
            }

            // Reject writes through [activeReg] or unexpected uses of activeReg before overwrite.
            if (activeReg != Register.None)
            {
                if (ins.Op0Kind == OpKind.Memory && ins.MemoryBase != Register.None
                    && BlockGraph.Normalize(ins.MemoryBase) == activeReg)
                    return null;
                if (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Memory && ins.MemoryBase != Register.None
                    && BlockGraph.Normalize(ins.MemoryBase) == activeReg)
                    return null;
                if (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex != Register.None
                    && BlockGraph.Normalize(ins.MemoryIndex) == activeReg)
                    return null;
                if (ins.Op0Kind == OpKind.Register && BlockGraph.Normalize(ins.Op0Register) == activeReg)
                {
                    // Plain overwrite drops activeReg when spilled; without a spill, cursor is corrupted.
                    if (ins.Mnemonic is Mnemonic.Mov or Mnemonic.Xor or Mnemonic.Lea)
                    {
                        if (spillDisp is null) return null;
                        activeReg = Register.None;
                        continue;
                    }
                    return null;
                }
                if (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Register
                    && BlockGraph.Normalize(ins.Op1Register) == activeReg)
                    return null;
            }

            // Calls clobber volatile activeReg; if spilled, reload must follow.
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (activeReg is Register.RAX or Register.RCX or Register.RDX)
                {
                    if (spillDisp is null) return null;
                    activeReg = Register.None;
                }
            }
        }

        if (reads.Count == 0 || incrementIndex < 0) return null;

        // If cursor is spilled at the latch back-edge, verify the latch loops back to the spill store (or updates a preheader spill).
        if (spillDisp is not null && spills.Count == 0) return null;
        if (spillDisp is not null && spills.Count > 0)
        {
            var headerSpill = spills.Count == 1 && instructions[headerIndex].IP == spills[0];
            var preheaderWithLatchUpdate = spills.Count == 2
                && spills[0] < instructions[headerIndex].IP
                && spills[1] > instructions[incrementIndex].IP;
            if (!headerSpill && !preheaderWithLatchUpdate) return null;
        }

        // Verify loop exit condition checks an index against [arr + 0x0C] (ArrayLengthOffset == 12).
        var sawLengthCmp = false;
        for (var idx = headerIndex; idx < latch.End; idx++)
        {
            if (graph.Elided.Contains(idx)) continue;
            var ins = instructions[idx];
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (ins.Mnemonic == Mnemonic.Cmp
                && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement32 == (uint)mem.ArrayLengthOffset
                && ins.MemorySize == MemorySize.UInt32)
            {
                sawLengthCmp = true;
                break;
            }
        }
        if (!sawLengthCmp) return null;

        // Verify no successor outside the loop expects cursorReg live-in.
        for (var start = headerIndex; start < latch.End;)
        {
            var block = graph.BlockAt(instructions[start].IP)!;
            if (block.Successors.Any(s => (s.Start < headerIndex || s.Start >= latch.End) && s.LiveIn.Contains(cursorReg)))
                return null;
            start = block.End;
        }

        // Verify the length-comparison index register was zero-initialized in the preheader (xor r, r / mov r, 0),
        // walking back across up to 2 trap-only null-check fallthrough blocks (MSVC emits `test arr,arr; je trap` before `lea`).
        var scanFloor = preheader.Start;
        var walkBlock = preheader;
        for (var step = 0; step < 2 && walkBlock.Predecessors.Count == 1; step++)
        {
            var prev = walkBlock.Predecessors[0];
            if (prev.End != walkBlock.Start || prev.Successors.Any(s => s != walkBlock && !graph.IsTrapTargetVa(s.Va)))
                break;
            scanFloor = prev.Start;
            walkBlock = prev;
        }
        var indexZeroed = false;
        for (var idx = Math.Max(scanFloor, seedIndex - 12); idx < headerIndex; idx++)
        {
            if (graph.Elided.Contains(idx)) continue;
            var ins = instructions[idx];
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if ((ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register == ins.Op1Register)
                || (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                    && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                    && ins.GetImmediate(1) == 0))
            {
                indexZeroed = true;
                break;
            }
        }
        if (!indexZeroed) return null;

        return new ProvenLoop(reads, instructions[incrementIndex].IP, spills, reloads);
    }
}
