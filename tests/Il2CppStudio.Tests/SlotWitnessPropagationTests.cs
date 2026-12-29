using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures for slot-witness propagation: a reinterpretation
/// whose producer is already proven (reference-typed field/local,
/// proven zero, null) and whose target slot type is known rewrites to
/// castclass / ldnull, and an integer spill local whose
/// stores are all proven references (or zero) and whose loads all flow
/// into one agreed reference slot is retyped to that slot type. An
/// asm producer recovers only when its payload proves the value (a
/// zero register, or a concrete allocation naming exactly the slot
/// type). A join with an unproven integer arm (unresolved call,
/// constant, arithmetic, asm, integer temp) retypes when no arm
/// contradicts the agreed slot, with the reinterpretation relocated
/// to that store. Any other unclassified producer or
/// store, a wrong-role arm, mixed target types, an address-taken
/// local, or a jump into the sequence declines and keeps the visible
/// residue. Generic shapes only.
/// </summary>
public sealed class SlotWitnessPropagationTests
{
    private sealed class Fixture
    {
        public required ModuleDefinition Module { get; init; }
        public required NativeIntrinsics Intrinsics { get; init; }
        public required CilMethodBody Body { get; init; }
        public required TypeDefinition Holder { get; init; }
        public CorLibTypeFactory CorLib => Module.CorLibTypeFactory;

        public CilLocalVariable AddLocal(TypeSignature type)
        {
            var local = new CilLocalVariable(type);
            Body.LocalVariables.Add(local);
            return local;
        }

        public FieldDefinition AddField(TypeSignature type, bool isStatic = false)
        {
            var field = new FieldDefinition("f" + Holder.Fields.Count,
                isStatic
                    ? FieldAttributes.Public | FieldAttributes.Static
                    : FieldAttributes.Public,
                new FieldSignature(type));
            Holder.Fields.Add(field);
            return field;
        }

        public void EmitReinterpret(TypeSignature target, bool box = true)
        {
            if (box) Body.Instructions.Add(CilOpCodes.Box, CorLib.Int64.Type);
            Body.Instructions.Add(CilOpCodes.Call, new MethodSpecification(
                Intrinsics.Reinterpret, new GenericInstanceMethodSignature([target])));
        }

        public void EmitAsm(string payload, TypeSignature target, bool box = false)
        {
            Body.Instructions.Add(CilOpCodes.Ldstr, payload);
            Body.Instructions.Add(CilOpCodes.Call, Intrinsics.Asm);
            EmitReinterpret(target, box);
        }

        public void EmitCallNative()
        {
            Body.Instructions.Add(CilOpCodes.Ldstr, "sub_0");
            Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            Body.Instructions.Add(CilOpCodes.Call, Intrinsics.CallNative);
        }

        public int Apply() => SlotWitnessPropagation.Apply(
            Body, Intrinsics, Module, [], isStatic: true);

        public int Apply(Func<TypeSignature, TypeSignature, IFieldDescriptor?> firstField) =>
            SlotWitnessPropagation.Apply(
                Body, Intrinsics, Module, [], isStatic: true, firstField);

        public int ApplyPrimitive(
            Func<TypeSignature, (IFieldDescriptor Field, TypeSignature Type)?> firstFieldPrimitive) =>
            SlotWitnessPropagation.Apply(
                Body, Intrinsics, Module, [], isStatic: true, null, firstFieldPrimitive);

        public bool Has(CilCode code) => Body.Instructions.Any(i => i.OpCode.Code == code);
    }

    private static Fixture NewFixture()
    {
        var module = new ModuleDefinition("SlotWitness", KnownCorLibs.SystemRuntime_v8_0_0_0);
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
        var holder = new TypeDefinition("Holder", "Synthetic",
            TypeAttributes.Public, corlib.Object.Type);
        module.TopLevelTypes.Add(holder);
        return new Fixture
        {
            Module = module,
            Intrinsics = intrinsics,
            Body = new CilMethodBody { InitializeLocals = true },
            Holder = holder,
        };
    }

    [Fact]
    public void ReferenceFieldProducer_BecomesCastclass()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void SameTypeProducer_DropsReinterpret()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.False(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void ReferenceProducerIntoValueSlot_Declines()
    {
        // Pointer-bit extraction is not unboxing: without proof the
        // slot holds a boxed value, the residue stays visible.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Object);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Unbox_Any));
    }

    [Fact]
    public void NullProducerIntoReferenceSlot_BecomesLdnull()
    {
        var f = NewFixture();
        f.Body.Instructions.Add(CilOpCodes.Ldnull);
        f.EmitReinterpret(f.CorLib.Object, box: false);
        f.Body.Instructions.Add(CilOpCodes.Throw);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void SpillLocalWithReferenceAndZeroStores_IsRetyped()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        // Reference arm and zero arm of a join spill into one local;
        // both loads flow into the same string slot.
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Castclass));
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void SpillLocalForwardingThroughSecondLocal_IsRetyped()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var first = f.AddLocal(f.CorLib.Int64);
        var second = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, first);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, first);
        f.Body.Instructions.Add(CilOpCodes.Stloc, second);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, first);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, second);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(2, f.Apply());
        Assert.Equal(ElementType.String, first.VariableType.ElementType);
        Assert.Equal(ElementType.String, second.VariableType.ElementType);
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void UnresolvedCallStore_RelocatesReinterpret()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldstr, "sub_0");
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Call, f.Intrinsics.CallNative);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        // The slot witness retypes the spill local; the unresolved
        // conversion stays visible at the store.
        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
    }

    [Fact]
    public void MixedTargetTypes_DeclineRetype()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        // The retype declines on mixed targets, but each load is
        // still proven by its reaching reference store.
        Assert.Equal(2, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void AddressTakenLocal_DeclinesRetype()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloca, local);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void NonZeroConstantProducer_Declines()
    {
        var f = NewFixture();
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void JumpIntoSequence_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.EmitReinterpret(f.CorLib.String);
        var box = f.Body.Instructions[1];
        f.Body.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel { Instruction = box });
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void ArithmeticLoadUse_DeclinesRetype()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 1L);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        // The retype declines on the arithmetic load use, but the
        // witnessed load is proven by its reaching reference store.
        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void BoxIntoObjectOrValueTypeSlot_DropsReinterpret()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I4, 7);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Box, f.CorLib.Int32.Type);
        f.Body.Instructions.Add(CilOpCodes.Call, new MethodSpecification(
            f.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([f.CorLib.Object])));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Box));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void BoxIntoClassSlot_RelocatesToConstantStore()
    {
        // Boxing an integer is not a string: the bits-as-reference
        // conversion stays visible, relocated to the constant store
        // that produced the witnessed load's value.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Box, f.CorLib.Int64.Type);
        f.Body.Instructions.Add(CilOpCodes.Call, new MethodSpecification(
            f.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([f.CorLib.String])));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
    }

    [Fact]
    public void ReferenceBitsComparedToZero_BecomesNullTest()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ceq);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.True(f.Has(CilCode.Ceq));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void ReferenceBitsSignedCompare_Declines()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Clt);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void ReferenceBitsBranchComparedToZero_BecomesNullTest()
    {
        // beq/bne.un/bgt.un/ble.un against zero depend only on
        // whether the bits are zero: exactly a null test, in the
        // branch spelling as in the ceq spelling.
        foreach (var branch in new[]
            { CilOpCodes.Beq, CilOpCodes.Bne_Un, CilOpCodes.Bgt_Un, CilOpCodes.Ble_Un })
        {
            var f = NewFixture();
            var local = f.AddLocal(f.CorLib.String);
            var target = new CilInstruction(CilOpCodes.Ret);
            f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
            f.EmitReinterpret(f.CorLib.Int64, box: false);
            f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            f.Body.Instructions.Add(branch, new CilInstructionLabel(target));
            f.Body.Instructions.Add(target);

            Assert.Equal(1, f.Apply());
            Assert.True(f.Has(CilCode.Ldnull));
            Assert.False(f.Has(CilCode.Call));
        }
    }

    [Fact]
    public void ReferenceBitsMaskedAllOnesThenTested_BecomesNullTest()
    {
        // An all-ones mask changes no bit the zero test reads.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        var target = new CilInstruction(CilOpCodes.Ret);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.And);
        f.Body.Instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel(target));
        f.Body.Instructions.Add(target);

        Assert.Equal(1, f.Apply());
        Assert.False(f.Has(CilCode.And));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void ReferenceBitsConvertedThenComparedToZero_BecomesNullTest()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Conv_U8);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ceq);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.False(f.Has(CilCode.Conv_U8));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void ReferenceBitsComparedToNonzeroOrMasked_Declines()
    {
        // A nonzero sentinel and a partial mask read bits a null
        // test does not: both keep the visible residue.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64, box: false);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 1L);
        f.Body.Instructions.Add(CilOpCodes.Ceq);
        f.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));

        var g = NewFixture();
        var gLocal = g.AddLocal(g.CorLib.String);
        var target = new CilInstruction(CilOpCodes.Ret);
        g.Body.Instructions.Add(CilOpCodes.Ldloc, gLocal);
        g.EmitReinterpret(g.CorLib.Int64, box: false);
        g.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0xFL);
        g.Body.Instructions.Add(CilOpCodes.And);
        g.Body.Instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel(target));
        g.Body.Instructions.Add(target);
        Assert.Equal(0, g.Apply());
        Assert.True(g.Has(CilCode.Call));
    }

    [Fact]
    public void JoinLoadBranchComparedToZero_RetypesWithLocal()
    {
        // An integer spill local with an unresolved store arm, one
        // witnessed load, and one load only branch-compared against
        // zero: the compare load is a null test once retyped, so it
        // does not block the join.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        var target = new CilInstruction(CilOpCodes.Ret);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Beq, new CilInstructionLabel(target));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(target);

        Assert.True(f.Apply() >= 1);
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Ldnull));
    }

    [Fact]
    public void IdentityMaskOverReferenceIntoSlot_BecomesCast()
    {
        // Constant-first all-ones mask with a conversion of the
        // proven reference in between: no bit changes.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.Body.Instructions.Add(CilOpCodes.And);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.False(f.Has(CilCode.And));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void IdentityMaskStoreArm_RetypesJoinLocal()
    {
        // An integer spill local whose only store is an all-ones
        // mask over a proven reference, loaded into that reference
        // slot: the store arm is the reference itself.
        var f = NewFixture();
        var spill = f.AddLocal(f.CorLib.Int64);
        var source = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, source);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.Body.Instructions.Add(CilOpCodes.And);
        f.Body.Instructions.Add(CilOpCodes.Stloc, spill);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, spill);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.True(f.Apply() >= 1);
        Assert.Equal(ElementType.String, spill.VariableType.ElementType);
        Assert.False(f.Has(CilCode.And));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void PartialMaskStoreArm_DeclinesJoinRetype()
    {
        var f = NewFixture();
        var spill = f.AddLocal(f.CorLib.Int64);
        var source = f.AddLocal(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0xFL);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, source);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.Body.Instructions.Add(CilOpCodes.And);
        f.Body.Instructions.Add(CilOpCodes.Stloc, spill);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, spill);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        f.Apply();
        Assert.Equal(ElementType.I8, spill.VariableType.ElementType);
    }

    [Fact]
    public void ProvenZeroIntoCastclass_BecomesLdnull()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Castclass, f.CorLib.String.Type);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.False(f.Has(CilCode.Castclass));
    }

    [Fact]
    public void ConcreteAllocationMarker_BecomesUninitializedObject()
    {
        // The allocation payload names exactly the slot type and the
        // definition is concrete: the value is a zeroed allocation of
        // that type before any constructor runs, nothing more.
        var f = NewFixture();
        var target = f.Holder.ToTypeSignature(false);
        var local = f.AddLocal(target);
        f.EmitAsm($"il2cpp_codegen_object_new({target.FullName})", target);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldtoken));
        Assert.True(f.Has(CilCode.Castclass));
        Assert.DoesNotContain(f.Body.Instructions,
            i => i.Operand is IMethodDescriptor m
                && (m.Name == "Asm" || m.Name == "Reinterpret"));
    }

    [Fact]
    public void DelegateAllocationMarker_Declines()
    {
        // A delegate allocation has no uninitialized-object form and
        // its target/method identity is not in the payload.
        var f = NewFixture();
        var multicast = new TypeReference(f.Module, f.CorLib.CorLibScope,
            "System", "MulticastDelegate");
        var handler = new TypeDefinition("Handler", "Synthetic",
            TypeAttributes.Public, multicast);
        f.Module.TopLevelTypes.Add(handler);
        var target = handler.ToTypeSignature(false);
        f.EmitAsm($"il2cpp_codegen_object_new({target.FullName})", target);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.False(f.Has(CilCode.Ldtoken));
    }

    [Fact]
    public void AbstractAllocationMarker_Declines()
    {
        var f = NewFixture();
        var shape = new TypeDefinition("Shape", "Synthetic",
            TypeAttributes.Public | TypeAttributes.Abstract, f.CorLib.Object.Type);
        f.Module.TopLevelTypes.Add(shape);
        var target = shape.ToTypeSignature(false);
        f.EmitAsm($"il2cpp_codegen_object_new({target.FullName})", target);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.False(f.Has(CilCode.Ldtoken));
    }

    [Fact]
    public void AllocationMarkerNamingAnotherType_Declines()
    {
        var f = NewFixture();
        var target = f.Holder.ToTypeSignature(false);
        f.EmitAsm("il2cpp_codegen_object_new(Synthetic.Other)", target);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.False(f.Has(CilCode.Ldtoken));
    }

    [Fact]
    public void StringAllocationMarker_Declines()
    {
        var f = NewFixture();
        f.EmitAsm("il2cpp_codegen_object_new(System.String)", f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.False(f.Has(CilCode.Ldtoken));
    }

    [Fact]
    public void ZeroRegisterMarker_BecomesLdnull()
    {
        var f = NewFixture();
        f.EmitAsm("xzr", f.CorLib.String, box: true);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void RegisterReadMarkerIntoReferenceSlot_Declines()
    {
        // The slot type alone does not prove what a register held.
        var f = NewFixture();
        f.EmitAsm("x19", f.CorLib.String, box: true);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void DereferenceMarkerIntoReferenceSlot_Declines()
    {
        var f = NewFixture();
        f.EmitAsm("*(x19+0x10)", f.CorLib.String, box: true);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void JumpIntoAllocationMarker_Declines()
    {
        var f = NewFixture();
        var target = f.Holder.ToTypeSignature(false);
        f.EmitAsm($"il2cpp_codegen_object_new({target.FullName})", target);
        var asmCall = f.Body.Instructions[1];
        f.Body.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel { Instruction = asmCall });
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.False(f.Has(CilCode.Ldtoken));
    }

    [Fact]
    public void ExactArmPlusUnresolvedCallJoin_IsRetyped()
    {
        // One arm proves exactly the slot type, the other is an
        // unresolved call; both loads flow into that slot. The local
        // retypes and the reinterpretation moves to the unresolved
        // store, where it stays visible.
        var f = NewFixture();
        var field = f.AddField(f.Holder.ToTypeSignature(false), isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.Class, local.VariableType.ElementType);
        // CallNative plus the one relocated reinterpretation remain;
        // the two load reinterpretations are gone.
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
        Assert.False(f.Has(CilCode.Castclass));
    }

    [Fact]
    public void ExactArmPlusUnresolvedTempAndZeroJoin_IsRetyped()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var temp = f.AddLocal(f.CorLib.Int64);
        var local = f.AddLocal(f.CorLib.Int64);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, temp);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, temp);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        // The join retypes first; its relocated reinterpretation
        // then witnesses the temp, which retypes in the next round.
        Assert.Equal(2, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.Equal(ElementType.String, temp.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
    }

    [Fact]
    public void UnresolvedJoinForwardingIntoSecondLocal_RetypesBoth()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var first = f.AddLocal(f.CorLib.Int64);
        var second = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, first);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, first);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, first);
        f.Body.Instructions.Add(CilOpCodes.Stloc, second);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, first);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, second);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(2, f.Apply());
        Assert.Equal(ElementType.String, first.VariableType.ElementType);
        Assert.Equal(ElementType.String, second.VariableType.ElementType);
        // CallNative plus the relocated reinterpretation only.
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
    }

    [Theory]
    [InlineData("object-arm")]
    [InlineData("zero-arm")]
    [InlineData("no-arm")]
    public void UnresolvedJoinWithoutContradictoryArm_Relocates(string variant)
    {
        // The agreed slot across all loads is the witness; an object
        // arm, a zero arm, or no other arm does not contradict it.
        // The reinterpretation relocates to the unresolved store.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        if (variant != "no-arm")
        {
            if (variant == "object-arm")
            {
                var field = f.AddField(f.CorLib.Object, isStatic: true);
                f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
            }
            else f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
            f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        }
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.Class, local.VariableType.ElementType);
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
    }

    [Fact]
    public void UnresolvedJoinWrongRoleArm_Declines()
    {
        // A proven string arm beside an unresolved arm contradicts
        // the class slot: casting it there would invent a checked
        // cast the body does not prove.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void UnresolvedJoinNetIncrease_Declines()
    {
        // Two unresolved stores and one witnessed load: relocation
        // would add an intrinsic, so the residue stays at the load.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Theory]
    [InlineData("arithmetic-arm")]
    [InlineData("constant-arm")]
    [InlineData("asm-arm")]
    [InlineData("mixed-temp")]
    public void IntegerArmJoin_RelocatesReinterpretToStore(string variant)
    {
        // A proven-integer arm of unproven identity (arithmetic over
        // 64-bit operands, a non-zero constant, an asm result, an
        // integer temp) relocates exactly like an unresolved call:
        // the local retypes to the witnessed slot and the
        // reinterpretation stays visible at that store.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        switch (variant)
        {
            case "arithmetic-arm":
                f.EmitCallNative();
                f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 1L);
                f.Body.Instructions.Add(CilOpCodes.Add);
                break;
            case "constant-arm":
                f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
                break;
            case "asm-arm":
                f.Body.Instructions.Add(CilOpCodes.Ldstr, "insn");
                f.Body.Instructions.Add(CilOpCodes.Call, f.Intrinsics.Asm);
                break;
            default:
                var temp = f.AddLocal(f.CorLib.Int64);
                f.EmitCallNative();
                f.Body.Instructions.Add(CilOpCodes.Stloc, temp);
                f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
                f.Body.Instructions.Add(CilOpCodes.Stloc, temp);
                f.Body.Instructions.Add(CilOpCodes.Ldloc, temp);
                break;
        }
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        // The relocated reinterpretation is the one box in the body.
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
    }

    [Theory]
    [InlineData("float-arm")]
    [InlineData("narrow-constant-arm")]
    [InlineData("unknown-width-arithmetic-arm")]
    [InlineData("self-forwarding-arm")]
    public void IntegerArmJoinUnprovenWidth_Declines(string variant)
    {
        // A floating producer, a narrow constant with no 64-bit
        // conversion, arithmetic whose operand width is unproven,
        // and a load of the local itself prove no exact 64-bit
        // integer bits to relocate.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        switch (variant)
        {
            case "float-arm":
                f.Body.Instructions.Add(CilOpCodes.Ldc_R8, 1.5);
                break;
            case "narrow-constant-arm":
                f.Body.Instructions.Add(CilOpCodes.Ldc_I4, -1);
                break;
            case "unknown-width-arithmetic-arm":
                var intLocal = f.AddLocal(f.CorLib.Int32);
                f.Body.Instructions.Add(CilOpCodes.Ldloc, intLocal);
                f.Body.Instructions.Add(CilOpCodes.Ldc_I4_1);
                f.Body.Instructions.Add(CilOpCodes.Add);
                break;
            default:
                f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
                break;
        }
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void ConstantArmManyLoads_ReducesIntrinsics()
    {
        // One constant arm and one unresolved arm beside eight
        // witnessed loads: two relocated reinterpretations replace
        // eight load reinterpretations.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        for (var i = 0; i < 8; i++)
        {
            f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
            f.EmitReinterpret(f.Holder.ToTypeSignature(false));
            f.Body.Instructions.Add(CilOpCodes.Pop);
        }
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.Class, local.VariableType.ElementType);
        Assert.Equal(2, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
    }

    [Fact]
    public void ConstantArmWrongRoleArm_Declines()
    {
        // A proven string arm beside a constant arm contradicts the
        // class slot exactly as beside an unresolved call.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void ConstantAndUnresolvedArmsNetIncrease_Declines()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, -1L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void UnresolvedJoinWithMixedTargets_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void UnresolvedJoinAddressTaken_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloca, local);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void DominatingZeroStore_BecomesLdnullDespiteLaterStore()
    {
        // The zero store is the only write reaching the load; the
        // later stores write values this load never sees.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        // Two later unproven arms block the join retype (net
        // increase), not the dominating-store proof.
        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.Equal(0, f.Body.Instructions.Count(i =>
            i.Operand is MethodSpecification spec
            && ReferenceEquals(spec.Method, f.Intrinsics.Reinterpret)));
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void DominatingReferenceStore_BecomesCastclass()
    {
        // A proven string store dominates the load into a class
        // slot; a later unresolved store blocks the join retype
        // (wrong-role arm) but not the dominating-store identity.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void DominatingExactReferenceStore_DropsReinterpret()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        // An arithmetic load use blocks the join retype.
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 1L);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.False(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Call));
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void BackEdgeConstantStore_Relocates()
    {
        // The back edge reaches the load carrying the later
        // constant store, so not every path is proven zero and the
        // dominating-store proof declines; the join retype instead
        // relocates the reinterpretation to the constant store.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        var entry = new CilInstruction(CilOpCodes.Nop);
        f.Body.Instructions.Add(entry);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Br,
            new CilInstructionLabel { Instruction = entry });
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
    }

    [Fact]
    public void JoinArmsZeroAndReference_ProveLoad()
    {
        // One arm stores zero, the other a proven string; the load
        // after the join is null-or-string, which a castclass to
        // the slot type already expresses. A later unresolved
        // store blocks the join retype, not this proof.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        var join = new CilInstruction(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I4_0);
        var zeroArm = new CilInstruction(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Brfalse,
            new CilInstructionLabel { Instruction = zeroArm });
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Br,
            new CilInstructionLabel { Instruction = join });
        f.Body.Instructions.Add(zeroArm);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(join);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void AddressTakenDominatingLocal_Declines()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloca, local);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void InterveningConstantStore_Relocates()
    {
        // The constant store intervenes between the zero store and
        // the load, so the dominating-store proof declines; the
        // join retype relocates the reinterpretation to it instead.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
    }

    [Fact]
    public void UnresolvedJoinArithmeticLoadUse_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 1L);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
    }

    [Fact]
    public void NullableSlotProducer_BecomesNullableConstructor()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Boolean, isStatic: true);
        var nullable = new GenericInstanceTypeSignature(
            f.Module.CorLibTypeFactory.CorLibScope
                .CreateTypeReference("System", "Nullable`1"), true,
            [f.CorLib.Boolean]);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.EmitReinterpret(nullable);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Newobj));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void NullableSlotWrongArgumentType_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Boolean, isStatic: true);
        var nullable = new GenericInstanceTypeSignature(
            f.Module.CorLibTypeFactory.CorLibScope
                .CreateTypeReference("System", "Nullable`1"), true,
            [f.CorLib.Int32]);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.EmitReinterpret(nullable);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void SignedPairProducer_DropsReinterpret()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.UInt32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void FloatToIntegerProducer_Declines()
    {
        // A float/integer bit cast is not a numeric conversion the
        // stack already performed; the residue stays visible.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Single);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void IdentityArithmeticOverReference_BecomesCastclass()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Add));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void ConversionOverReference_BecomesCastclass()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Conv_I8));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void NonIdentityArithmeticOverReference_Declines()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 16L);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void JoinWithNullTestLoad_Retypes()
    {
        // One load flows into the witnessed slot, another only tests
        // the bits against zero: both are the same null test once
        // the local is retyped.
        var f = NewFixture();
        var field = f.AddField(f.CorLib.String, isStatic: true);
        var local = f.AddLocal(f.CorLib.Int64);
        var done = new CilInstructionLabel();
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ceq);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Brfalse, done);
        done.Instruction = f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.String, local.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Ldnull));
        Assert.True(f.Has(CilCode.Ceq));
    }

    [Fact]
    public void ConstantArmJoin_RelocatesReinterpret()
    {
        // A constant-address arm is an unproven 64-bit result like
        // an unresolved call: with two witnessed loads the
        // reinterpretation relocates to the one store.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0x12345000L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.Equal(ElementType.Class, local.VariableType.ElementType);
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Call));
        Assert.Equal(1, f.Body.Instructions.Count(i => i.OpCode.Code == CilCode.Box));
    }

    [Fact]
    public void IdentityArithmeticConstantFirst_BecomesCastclass()
    {
        var f = NewFixture();
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Add);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Castclass));
        Assert.False(f.Has(CilCode.Add));
        Assert.False(f.Has(CilCode.Ldc_I8));
        Assert.False(f.Has(CilCode.Call));
    }

    [Fact]
    public void RetypeInsertions_DoNotStaleLaterProofs()
    {
        // Retyping the first local inserts a relocated
        // reinterpretation at each unproven store, shifting every
        // later index. A reaching-store proof for a load after
        // those insertions must read a graph of the shifted body,
        // not the predecessor lists of the body before them.
        var f = NewFixture();
        var joined = f.AddLocal(f.CorLib.Int64);
        var spill = f.AddLocal(f.CorLib.Int64);
        var field = f.AddField(f.CorLib.Object, isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0x12345000L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, joined);
        f.EmitCallNative();
        f.Body.Instructions.Add(CilOpCodes.Stloc, joined);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, joined);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, joined);
        f.EmitReinterpret(f.Holder.ToTypeSignature(false));
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.Body.Instructions.Add(CilOpCodes.Stloc, spill);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, spill);
        f.Body.Instructions.Add(CilOpCodes.Pop);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, spill);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.True(f.Apply() >= 2);
        Assert.Equal(ElementType.Class, joined.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Castclass));
        // Only the two relocated reinterpretations remain.
        Assert.Equal(2, f.Body.Instructions.Count(i =>
            i.Operand is MethodSpecification spec
            && ReferenceEquals(spec.Method, f.Intrinsics.Reinterpret)));
    }
    // A synthetic two-float struct: the layout resolver proves the
    // offset-zero field, so a reinterpretation of the struct value
    // to float is that field load. Without the resolver, or to any
    // other target type, the residue stays visible.
    private static (TypeDefinition Struct, FieldDefinition First) AddPairStruct(Fixture f)
    {
        var pair = new TypeDefinition("Pair", "Synthetic",
            TypeAttributes.Public | TypeAttributes.Sealed,
            f.CorLib.CorLibScope.CreateTypeReference("System", "ValueType"));
        var first = new FieldDefinition("first", FieldAttributes.Public,
            new FieldSignature(f.CorLib.Single));
        pair.Fields.Add(first);
        pair.Fields.Add(new FieldDefinition("second", FieldAttributes.Public,
            new FieldSignature(f.CorLib.Single)));
        f.Module.TopLevelTypes.Add(pair);
        return (pair, first);
    }

    [Fact]
    public void StructLocalFirstField_BecomesFieldLoad()
    {
        var f = NewFixture();
        var (pair, first) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Single);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.Apply((source, target) =>
            source.FullName == pair.FullName
            && target.ElementType == ElementType.R4 ? first : null);

        Assert.Equal(1, applied);
        Assert.True(f.Has(CilCode.Ldloca));
        Assert.True(f.Has(CilCode.Ldfld));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void StructFieldFirstField_MaterialisesTemp()
    {
        var f = NewFixture();
        var (pair, first) = AddPairStruct(f);
        var field = f.AddField(pair.ToTypeSignature(true), isStatic: true);
        f.Body.Instructions.Add(CilOpCodes.Ldsfld, field);
        f.EmitReinterpret(f.CorLib.Single);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.Apply((source, target) =>
            source.FullName == pair.FullName
            && target.ElementType == ElementType.R4 ? first : null);

        Assert.Equal(1, applied);
        Assert.True(f.Has(CilCode.Stloc));
        Assert.True(f.Has(CilCode.Ldloca));
        Assert.True(f.Has(CilCode.Ldfld));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void StructLocalReferenceFirstField_BecomesFieldLoad()
    {
        // A boxed struct flowing into a class slot whose type is
        // exactly its offset-zero reference field is that field
        // load: the low bytes of the struct are the reference.
        var f = NewFixture();
        var holder = new TypeDefinition("Holder", "Synthetic",
            TypeAttributes.Public | TypeAttributes.Sealed,
            f.CorLib.CorLibScope.CreateTypeReference("System", "ValueType"));
        var first = new FieldDefinition("first", FieldAttributes.Public,
            new FieldSignature(f.CorLib.String));
        holder.Fields.Add(first);
        holder.Fields.Add(new FieldDefinition("second", FieldAttributes.Public,
            new FieldSignature(f.CorLib.Int32)));
        f.Module.TopLevelTypes.Add(holder);
        var local = f.AddLocal(holder.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.Apply((source, target) =>
            source.FullName == holder.FullName
            && target.ElementType == ElementType.String ? first : null);

        Assert.Equal(1, applied);
        Assert.True(f.Has(CilCode.Ldloca));
        Assert.True(f.Has(CilCode.Ldfld));
        Assert.False(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void StructFirstField_WithoutResolverDeclines()
    {
        var f = NewFixture();
        var (pair, _) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Single);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Ldfld));
    }

    [Fact]
    public void StructFirstField_WrongTargetDeclines()
    {
        var f = NewFixture();
        var (pair, first) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.Apply((source, target) =>
            source.FullName == pair.FullName
            && target.ElementType == ElementType.R4 ? first : null);

        Assert.Equal(0, applied);
        Assert.True(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Ldfld));
    }

    [Fact]
    public void PrimitiveProducer_NarrowingBecomesConversion()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Conv_I4));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void PrimitiveProducer_FloatWideningBecomesConversion()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Single);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Double);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Conv_R8));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void PrimitiveProducer_UnsignedWideningZeroExtends()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.UInt32);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, f.Apply());
        Assert.True(f.Has(CilCode.Conv_U8));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void PrimitiveProducer_BooleanManufactureDeclines()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Boolean);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
    }

    [Fact]
    public void StructFirstFieldPrimitive_WideningBecomesFieldLoad()
    {
        // The offset-zero field is a proven float and the slot is
        // the wider float: the field load plus the exact numeric
        // conversion is the whole value.
        var f = NewFixture();
        var (pair, first) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Double);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.ApplyPrimitive(source =>
            source.FullName == pair.FullName
                ? (first, f.CorLib.Single) : null);

        Assert.Equal(1, applied);
        Assert.True(f.Has(CilCode.Ldloca));
        Assert.True(f.Has(CilCode.Ldfld));
        Assert.True(f.Has(CilCode.Conv_R8));
        Assert.False(f.Has(CilCode.Box));
    }

    [Fact]
    public void StructFirstFieldPrimitive_FloatToIntegerDeclines()
    {
        // A float field into an integer slot is ambiguous between
        // a bit cast and a numeric conversion; it stays residue.
        var f = NewFixture();
        var (pair, first) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        var applied = f.ApplyPrimitive(source =>
            source.FullName == pair.FullName
                ? (first, f.CorLib.Single) : null);

        Assert.Equal(0, applied);
        Assert.True(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Ldfld));
    }

    [Fact]
    public void StructFirstFieldPrimitive_WithoutResolverDeclines()
    {
        var f = NewFixture();
        var (pair, _) = AddPairStruct(f);
        var local = f.AddLocal(pair.ToTypeSignature(true));
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.EmitReinterpret(f.CorLib.Int32);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
        Assert.False(f.Has(CilCode.Ldfld));
    }

}
