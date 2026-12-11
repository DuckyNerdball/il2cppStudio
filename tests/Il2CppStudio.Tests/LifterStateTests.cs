using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Cover for the x64 lift rules that make a spilled argument resolvable at a join: the callee-save prologue/epilogue
/// classifier, the entry-frame home-slot carry-over, and its iterator carve-out. These are corpus-verified through the
/// export, but the rules themselves are invisible to the transform tests, so each is pinned here.
/// </summary>
public sealed class LifterStateTests
{
    private static (RegisterTracker Regs, ArgExpr Arg, ArgExpr OtherArg) NewTracker()
    {
        var module = new ModuleDefinition("LifterState", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var type = new TypeDefinition("Fixture", "Sample", TypeAttributes.Public, corlib.Object.Type);
        var method = new MethodDefinition("Read",
            MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
            MethodSignature.CreateStatic(corlib.Void, 0, [corlib.Object, corlib.Int32]));
        method.ParameterDefinitions.Add(new ParameterDefinition(1, "this", 0));
        method.ParameterDefinitions.Add(new ParameterDefinition(2, "count", 0));
        type.Methods.Add(method);
        module.TopLevelTypes.Add(type);
        var regs = new RegisterTracker(new CilMethodBody(), corlib);
        return (regs, new ArgExpr(method.Parameters[0], corlib.Object), new ArgExpr(method.Parameters[1], corlib.Int32));
    }

    private static NativeBlock NewBlock() => new() { Start = 0, End = 1, Va = 0x1000 };

    /// <summary>Decodes one instruction from raw bytes so the classifier is fed real Iced state.</summary>
    private static Instruction Decode(params byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instruction = new Instruction();
        decoder.Decode(out instruction);
        return instruction;
    }

    [Fact]
    public void PrologueSaveAndEpilogueRestore_AreRecognised()
    {
        // mov [rsp+8], rbx
        Assert.True(CalleeSaveElision.TryMatch(Decode(0x48, 0x89, 0x5C, 0x24, 0x08), out var saved, out var isStore));
        Assert.Equal(Register.RBX, saved);
        Assert.True(isStore);

        // mov rbx, [rsp+70h]  — the epilogue load, 0x68 below the entry RSP once the frame is accounted for
        Assert.True(CalleeSaveElision.TryMatch(Decode(0x48, 0x8B, 0x5C, 0x24, 0x70), out var restored, out isStore));
        Assert.Equal(Register.RBX, restored);
        Assert.False(isStore);
    }

    [Fact]
    public void PrologueClassifier_RejectsWhatIsNotARegisterSave()
    {
        // mov [rsp+10h], eax — a 4-byte temporary spill, not a callee-saved register
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x89, 0x44, 0x24, 0x10), out _, out _));

        // mov [rax+rcx+8], rbx — indexed, so not a simple frame slot
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x48, 0x89, 0x5C, 0x08, 0x08), out _, out _));

        // add rsp, 8 — a frame adjustment, not a move
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x48, 0x83, 0xC4, 0x08), out _, out _));
    }

    [Fact]
    public void SaveSlot_IsTheEntryFrameShadowSpaceOnly()
    {
        Assert.True(CalleeSaveElision.IsSaveSlot(0x8));
        Assert.True(CalleeSaveElision.IsSaveSlot(0x20));
        Assert.True(CalleeSaveElision.IsSaveSlot(0x27));
        // Incoming stack arguments start here, so they are values, not saves.
        Assert.False(CalleeSaveElision.IsSaveSlot(0x28));
        Assert.False(CalleeSaveElision.IsSaveSlot(0x7));
        // Frame-local slots are path dependent.
        Assert.False(CalleeSaveElision.IsSaveSlot(-0x8));
    }

    [Fact]
    public void CalleeSaveRegistry_IsScopedBySlotAndRegister()
    {
        var (regs, _, _) = NewTracker();
        regs.NoteCalleeSave(0x8, Register.RBX);

        Assert.True(regs.IsCalleeSaveRestore(0x8, Register.RBX));
        // A sub-register names the same save.
        Assert.True(regs.IsCalleeSaveRestore(0x8, Register.EBX));
        Assert.False(regs.IsCalleeSaveRestore(0x10, Register.RBX));
        Assert.False(regs.IsCalleeSaveRestore(0x8, Register.RSI));
    }

    [Fact]
    public void SpilledArguments_SurviveAJoinWithoutPredecessorRecord()
    {
        var (regs, thisArg, countArg) = NewTracker();
        regs.SetSlot(0x8, thisArg);
        regs.SetSlot(0x10, countArg);

        // Reached without a predecessor record: a jump-table target or a shared epilogue.
        regs.EnterBlock(NewBlock(), isEntry: false);

        Assert.Same(thisArg, regs.GetSlot(0x8));
        Assert.Same(countArg, regs.GetSlot(0x10));
    }

    [Fact]
    public void TemporariesAndFrameLocals_AreDroppedAtTheSameJoin()
    {
        var (regs, thisArg, _) = NewTracker();
        regs.SetSlot(0x8, thisArg);
        regs.SetSlot(-0x8, thisArg);                       // frame-local slot, path dependent
        regs.SetSlot(0x18, new ConstExpr(0x2A, ValueKind.I4)); // scratch use of the home area

        regs.EnterBlock(NewBlock(), isEntry: false);

        Assert.Same(thisArg, regs.GetSlot(0x8));
        Assert.Null(regs.GetSlot(-0x8));
        Assert.Null(regs.GetSlot(0x18));
    }

    [Fact]
    public void IteratorMoveNext_KeepsNoHomeSlots()
    {
        var (regs, thisArg, _) = NewTracker();
        regs.KeepHomeSlotsEnabled = false;
        regs.SetSlot(0x8, thisArg);

        regs.EnterBlock(NewBlock(), isEntry: false);

        // The coroutine pass rebuilds these bodies from their dispatch shape; a resolved `this` there breaks it.
        Assert.Null(regs.GetSlot(0x8));
    }

    [Fact]
    public void ReferenceSlotValues_AreUnifiedByPhiAtJoin()
    {
        // A reference slot assigned on one predecessor (allocation) and null on the other must
        // survive the join as a phi local instead of being dropped to a default read.
        var (regs, listLocal, join) = PhiScenario();

        var phi = Assert.IsType<LocalExpr>(regs.GetSlot(24));

        Assert.NotSame(listLocal, phi.Local);
        Assert.True(SignatureComparer.Default.Equals(phi.Local.VariableType, listLocal.VariableType));
    }

    [Fact]
    public void ReferenceSlotValues_StayDroppedInIteratorBodies()
    {
        // Same join inside an iterator MoveNext: the carve-out keeps the lifted shape untouched.
        var (regs, _, _) = PhiScenario(keepHomeSlots: false);

        Assert.Null(regs.GetSlot(24));
    }

    private static (RegisterTracker Regs, CilLocalVariable ListLocal, NativeBlock Join) PhiScenario(bool keepHomeSlots = true)
    {
        var module = new ModuleDefinition("Phi", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var listRef = new TypeReference(module, corlib.CorLibScope, "System.Collections.Generic", "List`1");
        var listType = new GenericInstanceTypeSignature(listRef, false, new TypeSignature[] { corlib.Int32 });
        var regs = new RegisterTracker(new CilMethodBody(), corlib) { KeepHomeSlotsEnabled = keepHomeSlots };
        var listLocal = regs.NewLocal(listType);

        var predA = NewBlock();
        var predB = NewBlock();
        var join = NewBlock();
        predA.Successors.Add(join);
        predB.Successors.Add(join);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.SetSlot(24, new LocalExpr(listLocal));
        var (ctxA, _) = NewEmitContext(out _);
        regs.SpillLiveOut(ctxA, predA);

        regs.SetSlot(24, new ConstExpr(0, ValueKind.I4));
        var (ctxB, _) = NewEmitContext(out _);
        regs.SpillLiveOut(ctxB, predB);

        regs.EnterBlock(join, isEntry: false);
        return (regs, listLocal, join);
    }

    /// <summary>An emit context over a bare module; only the methods the conversion paths name are fabricated.</summary>
    private static (EmitContext Ctx, CilInstructionCollection Il) NewEmitContext(out ModuleDefinition module)
    {
        module = new ModuleDefinition("EmitAs", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var intrinsicsType = new TypeDefinition("NativeIntrinsics", "Il2CppStudio.Native",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, corlib.Object.Type);
        MethodDefinition Dummy(string name, MethodSignature sig)
        {
            var m = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, sig);
            intrinsicsType.Methods.Add(m);
            return m;
        }

        var reinterpret = Dummy("Reinterpret",
            MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object]));
        reinterpret.GenericParameters.Add(new GenericParameter("T"));
        var intrinsics = new NativeIntrinsics
        {
            Type = intrinsicsType,
            Asm = Dummy("Asm", MethodSignature.CreateStatic(corlib.Int64, 0, [corlib.String])),
            Stmt = Dummy("Stmt", MethodSignature.CreateStatic(corlib.Void, 0, [corlib.String])),
            CallNative = Dummy("CallNative", MethodSignature.CreateStatic(corlib.Int64, 0,
                [corlib.String, corlib.Int64, corlib.Int64, corlib.Int64, corlib.Int64])),
            Reinterpret = reinterpret,
            AsRef = Dummy("AsRef",
                MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object])),
        };
        module.TopLevelTypes.Add(intrinsicsType);
        var il = new CilInstructionCollection(new CilMethodBody());
        return (new EmitContext(il, module, intrinsics), il);
    }

    [Fact]
    public void FloatZeroToAReferenceTargetEmitsLdnull()
    {
        // Native code zeroes a reference-sized slot through XMM (`xorps` + `movsd`), so the value arrives as a
        // float zero; a reference field must read as null, not `Reinterpret<…>(0f)`.
        var (ctx, il) = NewEmitContext(out var module);

        Expr.EmitAs(ctx, new FloatExpr(0, true), module.CorLibTypeFactory.String);

        Assert.Single(il);
        Assert.Equal(CilCode.Ldnull, il[0].OpCode.Code);
    }

    [Fact]
    public void NegativeFloatZeroToAReferenceTargetKeepsTheReinterpret()
    {
        // -0f compares equal to 0f but its sign bit is set: those bits are not a null pointer.
        var (ctx, il) = NewEmitContext(out var module);

        Expr.EmitAs(ctx, new FloatExpr(-0.0, true), module.CorLibTypeFactory.String);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Ldnull);
    }

    [Fact]
    public void UnresolvedLocalAddressesAreNamedByVariableIndex()
    {
        // `*(LocalExpr + 0x8)` named nothing; the address form carries the variable index so the same local
        // reads the same way at every site of a method.
        var (_, _) = NewEmitContext(out var module);
        var body = new CilMethodBody();
        var first = new CilLocalVariable(module.CorLibTypeFactory.String);
        body.LocalVariables.Add(first);
        var second = new CilLocalVariable(module.CorLibTypeFactory.Int32);
        body.LocalVariables.Add(second);

        Assert.Equal("V_0", new LocalExpr(first).DescribeAddress());
        Assert.Equal("V_1", new LocalExpr(second).DescribeAddress());
        var binary = new BinaryExpr(CilOpCodes.Add, new LocalExpr(first), new ConstExpr(8, ValueKind.I8), ValueKind.I8);
        Assert.Equal("(add V_0, 0x8)", binary.DescribeAddress());
    }
}
