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
/// type). Any unclassified producer or store, mixed target types, an
/// address-taken local, or a jump into the sequence declines and keeps
/// the visible residue. Generic shapes only.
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

        public int Apply() => SlotWitnessPropagation.Apply(
            Body, Intrinsics, Module, [], isStatic: true);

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
    public void UnresolvedCallStore_DeclinesRetype()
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

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
        Assert.True(f.Has(CilCode.Call));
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

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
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

        Assert.Equal(0, f.Apply());
        Assert.Equal(ElementType.I8, local.VariableType.ElementType);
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
    public void BoxIntoClassSlot_Declines()
    {
        // Boxing an integer is not a string: bits-as-reference stays
        // visible residue.
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 7L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldloc, local);
        f.Body.Instructions.Add(CilOpCodes.Box, f.CorLib.Int64.Type);
        f.Body.Instructions.Add(CilOpCodes.Call, new MethodSpecification(
            f.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([f.CorLib.String])));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(0, f.Apply());
        Assert.True(f.Has(CilCode.Call));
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
}
