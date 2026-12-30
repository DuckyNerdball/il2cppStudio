using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic unit tests for Wave 4 Pareto recovery (zero external fixtures, zero skips).
/// </summary>
public sealed class ParetoWave4Tests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong TypeInfoVa = 0x180100000;

    private static IReadOnlyList<Instruction> Assemble64(Action<Assembler> build, ulong baseVa = BaseVa)
    {
        var asm = new Assembler(64);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), baseVa);
        var bytes = stream.ToArray();
        var decoder = Decoder.Create(64, bytes, baseVa);
        var list = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static BlockGraph MakeWin64Graph(
        IReadOnlyList<Instruction> ins,
        Func<ulong, MetadataUsage?>? tryGetUsage = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var image = new TestImage();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, tryGetUsage: tryGetUsage ?? (va =>
                va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 42) : null));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void StaticFieldsOffsetFor_HandlesV39V107AndV108OnBothWidths()
    {
        Assert.Equal(0xB8, MemoryResolver.StaticFieldsOffsetFor(8, 39));
        Assert.Equal(0xA0, MemoryResolver.StaticFieldsOffsetFor(8, 107));
        Assert.Equal(0x98, MemoryResolver.StaticFieldsOffsetFor(8, 108));
        Assert.Equal(0x98, MemoryResolver.StaticFieldsOffsetFor(8, 112));

        Assert.Equal(0x5C, MemoryResolver.StaticFieldsOffsetFor(4, 39));
        Assert.Equal(0x50, MemoryResolver.StaticFieldsOffsetFor(4, 107));
        Assert.Equal(0x4C, MemoryResolver.StaticFieldsOffsetFor(4, 108));
        Assert.Equal(0x4C, MemoryResolver.StaticFieldsOffsetFor(4, 112));
    }

    [Fact]
    public void RuntimeHelperAnchors_AnchorsStaticFieldDataExport()
    {
        using var image = new TestImage();
        var reader = new VirtualReader(image);
        const ulong exportVa = 0x180001000;
        var map = RuntimeHelperAnchors.Build(reader, [("il2cpp_class_get_static_field_data", exportVa)]);
        Assert.True(map.TryGetValue(exportVa, out var info));
        Assert.Equal(RuntimeHelperKind.StaticFieldsLoad, info.Kind);
        Assert.Equal("il2cpp_class_get_static_field_data", info.Api);
    }

    [Fact]
    public void Win64CachedTypeObject_MatchesExpectedBodyAndRejectsUnexpectedStore()
    {
        const ulong typeObjTarget = 0x180020000;
        var positive = Assemble64(a =>
        {
            var hit = a.CreateLabel();
            a.push(rbx);
            a.sub(rsp, 0x20);
            a.mov(rax, __qword_ptr[rcx + 0xD0]);
            a.mov(rbx, rcx);
            a.test(rax, rax);
            a.jne(hit);
            a.add(rcx, 0x20);
            a.call(typeObjTarget);
            a.mov(__qword_ptr[rbx + 0xD0], rax);
            a.Label(ref hit);
            a.add(rsp, 0x20);
            a.pop(rbx);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.IsWin64CachedTypeObjectInstructions(positive, va => va == typeObjTarget));
        Assert.False(RuntimeHelperMap.IsWin64CachedTypeObjectInstructions(positive, _ => false));

        var unexpectedStore = Assemble64(a =>
        {
            var hit = a.CreateLabel();
            a.push(rbx);
            a.sub(rsp, 0x20);
            a.mov(rax, __qword_ptr[rcx + 0xD0]);
            a.mov(rbx, rcx);
            a.test(rax, rax);
            a.jne(hit);
            a.add(rcx, 0x20);
            a.call(typeObjTarget);
            a.mov(__qword_ptr[rbx + 0x40], rax);
            a.mov(__qword_ptr[rbx + 0xD0], rax);
            a.Label(ref hit);
            a.add(rsp, 0x20);
            a.pop(rbx);
            a.ret();
        });
        Assert.False(RuntimeHelperMap.IsWin64CachedTypeObjectInstructions(unexpectedStore, va => va == typeObjTarget));
    }

    [Fact]
    public void IsAutoFinallyDisposeGuard_MatchesIndirectSlotAndRejectsMissingIdisposable()
    {
        const ulong isInstVa = 0x180021000;
        const ulong lookupVa = 0x180022000;
        const ulong dispVa = 0x180150000;

        var body = Assemble64(a =>
        {
            var done = a.CreateLabel();
            a.push(rbx);
            a.sub(rsp, 0x20);
            a.mov(rbx, rcx);
            a.mov(rcx, __qword_ptr[rcx]);
            a.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.RDX, new MemoryOperand(Register.RIP, (long)dispVa)));
            a.mov(rcx, __qword_ptr[rcx]);
            a.call(isInstVa);
            a.mov(rdx, __qword_ptr[rbx + 8]);
            a.mov(__qword_ptr[rdx], rax);
            a.mov(rax, __qword_ptr[rbx + 8]);
            a.cmp(__qword_ptr[rax], 0);
            a.je(done);
            a.mov(rbx, __qword_ptr[rax]);
            a.xor(ecx, ecx);
            a.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.R8, new MemoryOperand(Register.RIP, (long)dispVa)));
            a.mov(rdx, rbx);
            a.call(lookupVa);
            a.mov(rcx, rbx);
            a.mov(rdx, __qword_ptr[rax + 8]);
            a.add(rsp, 0x20);
            a.pop(rbx);
            a.jmp(__qword_ptr[rax]);
            a.Label(ref done);
            a.add(rsp, 0x20);
            a.pop(rbx);
            a.ret();
        });

        RuntimeHelperKind KindOf(ulong va) => va switch
        {
            isInstVa => RuntimeHelperKind.IsInst,
            lookupVa => RuntimeHelperKind.InterfaceLookup,
            _ => RuntimeHelperKind.Unknown,
        };

        Assert.True(RuntimeHelperMap.IsAutoFinallyDisposeGuardInstructions(body, KindOf, va => va == dispVa));
        Assert.False(RuntimeHelperMap.IsAutoFinallyDisposeGuardInstructions(body, KindOf, _ => false));
        Assert.False(RuntimeHelperMap.IsAutoFinallyDisposeGuardInstructions(body, _ => RuntimeHelperKind.Unknown, va => va == dispVa));
    }

    [Fact]
    public void IsProvenArrayBackingSlot_HandlesAliasedFreshArrayAndRejectsUnknownStore()
    {
        const ulong initVa = 0x180030000;
        const ulong rgctxVa = 0x180031000;
        const ulong arrNewVa = 0x180032000;
        const ulong wbVa = 0x180033000;

        RuntimeHelperKind KindOf(ulong va) => va switch
        {
            initVa => RuntimeHelperKind.MetadataInit,
            arrNewVa => RuntimeHelperKind.ArrayNew,
            wbVa => RuntimeHelperKind.WriteBarrier,
            _ => RuntimeHelperKind.Unknown,
        };

        var positive = Assemble64(a =>
        {
            var alloc = a.CreateLabel();
            var done = a.CreateLabel();
            a.push(rbx);
            a.mov(esi, edx);
            a.mov(rbx, rcx);
            a.call(initVa);
            a.mov(rcx, rdi);
            a.call(rgctxVa);
            a.cmp(__qword_ptr[rbx], 0);
            a.je(alloc);
            a.mov(rax, __qword_ptr[rbx]);
            a.cmp(__dword_ptr[rax + 0x18], esi);
            a.je(done);
            a.Label(ref alloc);
            a.mov(edx, esi);
            a.call(arrNewVa);
            a.mov(rdx, rax);
            a.mov(__qword_ptr[rbx], rax);
            a.mov(rcx, rbx);
            a.call(wbVa);
            a.mov(rax, __qword_ptr[rbx]);
            a.Label(ref done);
            a.pop(rbx);
            a.ret();
        });
        Assert.True(LifterDriver.IsProvenArrayBackingSlot(positive, Register.RCX, KindOf, 0x18));

        // Negative: writes an unallocated register into *slot.
        var negative = Assemble64(a =>
        {
            a.push(rbx);
            a.mov(rbx, rcx);
            a.call(arrNewVa);
            a.mov(__qword_ptr[rbx], rsi);
            a.pop(rbx);
            a.ret();
        });
        Assert.False(LifterDriver.IsProvenArrayBackingSlot(negative, Register.RCX, KindOf, 0x18));

        // Negative: dereferences loaded array at an offset other than arrayLenOffset.
        var badOffset = Assemble64(a =>
        {
            var alloc = a.CreateLabel();
            a.push(rbx);
            a.mov(rbx, rcx);
            a.cmp(__qword_ptr[rbx], 0);
            a.je(alloc);
            a.mov(rax, __qword_ptr[rbx]);
            a.cmp(__dword_ptr[rax + 0x20], esi);
            a.Label(ref alloc);
            a.call(arrNewVa);
            a.mov(__qword_ptr[rbx], rax);
            a.pop(rbx);
            a.ret();
        });
        Assert.False(LifterDriver.IsProvenArrayBackingSlot(badOffset, Register.RCX, KindOf, 0x18));
    }

    [Fact]
    public void IfaceSlotTailCall_SupportsV107AndV112IfaceTableOffsets()
    {
        const ulong slowVa = 0x180040000;
        static IReadOnlyList<Instruction> BuildDispatch(int ifaceCountOff, int ifaceTableOff) => Assemble64(a =>
        {
            var loop = a.CreateLabel();
            var slow = a.CreateLabel();
            var found = a.CreateLabel();
            a.push(rbx);
            a.sub(rsp, 0x20);
            a.mov(rax, __qword_ptr[rcx]);
            a.movzx(r9d, __word_ptr[rax + ifaceCountOff]);
            a.test(r9d, r9d);
            a.je(slow);
            a.mov(r10, __qword_ptr[rax + ifaceTableOff]);
            a.xor(r8d, r8d);
            a.Label(ref loop);
            a.cmp(__qword_ptr[r10 + r8 * 8], rdx);
            a.je(found);
            a.inc(r8d);
            a.cmp(r8d, r9d);
            a.jb(loop);
            a.Label(ref slow);
            a.call(slowVa);
            a.jmp(__qword_ptr[rax]);
            a.Label(ref found);
            a.mov(eax, __dword_ptr[r10 + r8 * 8 + 8]);
            a.shl(rax, 4);
            a.add(rax, 0x138);
            a.jmp(__qword_ptr[rax]);
        });

        var v107 = BuildDispatch(0x12E, 0x98);
        Assert.True(RuntimeHelperMap.IsIfaceTailDispatchInstructions(v107, 0x12E, 0x98));
        Assert.False(RuntimeHelperMap.IsIfaceTailDispatchInstructions(v107, 0x12E, 0xB0));

        var v112 = BuildDispatch(0x12E, 0x90);
        Assert.True(RuntimeHelperMap.IsIfaceTailDispatchInstructions(v112, 0x12E, 0x90));
        Assert.False(RuntimeHelperMap.IsIfaceTailDispatchInstructions(v112, 0x12E, 0x98));
    }

    [Fact]
    public void RecoverInlinedStelemCovarianceChecks_ElidesProvenV112CheckAndRejectsMissingThrow()
    {
        const ulong isInstVa = 0x180050000;
        const ulong trapFactoryVa = 0x180051000;
        const ulong raiseVa = 0x180052000;

        var positive = Assemble64(a =>
        {
            var slow = a.CreateLabel();
            var store = a.CreateLabel();
            var trap = a.CreateLabel();
            a.test(rax, rax);
            a.je(store);
            a.mov(rdi, rax);
            a.mov(r10, __qword_ptr[rsi]);
            a.mov(r8, __qword_ptr[rdi]);
            a.mov(rdx, __qword_ptr[r10 + 0x40]);
            a.cmp(r8, rdx);
            a.je(store);
            a.cmp(__byte_ptr[rdx + 0x130], 0);
            a.je(slow);
            a.movzx(ecx, __byte_ptr[rdx + 0x130]);
            a.cmp(__byte_ptr[r8 + 0x130], cl);
            a.jb(slow);
            a.movzx(r11d, cl);
            a.mov(r9, __qword_ptr[r8 + 0xA8]);
            a.cmp(__qword_ptr[r9 + r11 * 8 - 8], rdx);
            a.je(store);
            a.Label(ref slow);
            a.mov(rcx, rdi);
            a.call(isInstVa);
            a.test(rax, rax);
            a.je(trap);
            a.Label(ref store);
            a.mov(__qword_ptr[rsi + 0x20], rdi);
            a.ret();
            a.Label(ref trap);
            a.call(trapFactoryVa);
            a.mov(rcx, rax);
            a.call(raiseVa);
        });

        RuntimeHelperKind KindOf(ulong va) => va switch
        {
            isInstVa => RuntimeHelperKind.IsInst,
            trapFactoryVa => RuntimeHelperKind.ExceptionFactory,
            raiseVa => RuntimeHelperKind.Raise,
            _ => RuntimeHelperKind.Unknown,
        };

        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            var g1 = MakeWin64Graph(positive);
            var n = InlinedTypeTestRecovery.RecoverInlinedStelemCovarianceChecks(
                g1, 0x40, 0xA8, 0x130, KindOf, va => va == positive[^3].IP);
            Assert.Equal(1, n);

            // Negative: no trap/raise on slow path.
            var g2 = MakeWin64Graph(positive);
            var nNeg = InlinedTypeTestRecovery.RecoverInlinedStelemCovarianceChecks(
                g2, 0x40, 0xA8, 0x130, _ => RuntimeHelperKind.Unknown, _ => false);
            Assert.Equal(0, nNeg);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void GlobalMetadata_ReadV108Rgctx_SupportsStride5AndStride8AndSkipsPairSecondHalves()
    {
        var img = new Il2CppStudio.Core.Metadata.Il2CppImageDefinition(
            0, 0, 0, 0, 0, 0, -1, 0x20000001u, 0, 0, RgctxRangesStart: 12, RgctxRangesCount: 3);
        Assert.Equal(12u, img.RgctxRangesStart);
        Assert.Equal(3u, img.RgctxRangesCount);

        // Stride-5 layout (v112): byte kind + i32 data.
        // Entries: Class(2, 100), ConstrainedType(5, 200), ConstrainedMethod(6, 201), FieldOffsetType(7, 300), FieldOffsetField(8, 301), Method(3, 400).
        using var ms5 = new MemoryStream();
        using (var bw = new BinaryWriter(ms5, System.Text.Encoding.UTF8, leaveOpen: true))
        {
            bw.Write((byte)2); bw.Write(100);
            bw.Write((byte)5); bw.Write(200);
            bw.Write((byte)6); bw.Write(201);
            bw.Write((byte)7); bw.Write(300);
            bw.Write((byte)8); bw.Write(301);
            bw.Write((byte)3); bw.Write(400);
        }
        var decoded5 = Il2CppStudio.Core.Metadata.GlobalMetadata.DecodeV108RgctxValues(ms5.ToArray(), 6, 5);
        Assert.NotNull(decoded5);
        Assert.Equal(6, decoded5!.Length);
        var slots5 = Il2CppStudio.Core.Metadata.GlobalMetadata.FilterV108RgctxSlots(decoded5);
        Assert.Equal(4, slots5.Length);
        Assert.Equal(100, slots5[0].Index);
        Assert.Equal(200, slots5[1].Index);
        Assert.Equal(300, slots5[2].Index);
        Assert.Equal(400, slots5[3].Index);
        Assert.Equal(Il2CppRgctxDataType.Method, slots5[3].Kind);

        // Stride-8 layout (v108): i32 kind + i32 data.
        using var ms8 = new MemoryStream();
        using (var bw = new BinaryWriter(ms8, System.Text.Encoding.UTF8, leaveOpen: true))
        {
            bw.Write(2); bw.Write(42);
            bw.Write(3); bw.Write(99);
        }
        var decoded8 = Il2CppStudio.Core.Metadata.GlobalMetadata.DecodeV108RgctxValues(ms8.ToArray(), 2, 8);
        Assert.NotNull(decoded8);
        Assert.Equal(2, decoded8!.Length);
        Assert.Equal(Il2CppRgctxDataType.Class, decoded8[0].Kind);
        Assert.Equal(42, decoded8[0].Index);
        Assert.Equal(Il2CppRgctxDataType.Method, decoded8[1].Kind);
        Assert.Equal(99, decoded8[1].Index);

        Assert.Null(Il2CppStudio.Core.Metadata.GlobalMetadata.DecodeV108RgctxValues(ms8.ToArray(), 2, 6));
    }

    // --- Wave 4B Pure-Synthetic Unit Tests ---

    [Fact]
    public void RuntimeHelperEmitter_IsReferenceConstrainedParameter_ClassVsInterfaceVsUnconstrained()
    {
        var module = new ModuleDefinition("RefConstraintTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;

        var baseClass = new TypeDefinition("Test", "MyBase", TypeAttributes.Public | TypeAttributes.Class, corlib.Object.ToTypeDefOrRef());
        var iface = new TypeDefinition("Test", "IMyIface", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var valType = new TypeDefinition("Test", "MyStruct", TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed, corlib.Object.ToTypeDefOrRef());
        valType.BaseType = new TypeReference(module, corlib.CorLibScope, "System", "ValueType");
        module.TopLevelTypes.Add(baseClass);
        module.TopLevelTypes.Add(iface);
        module.TopLevelTypes.Add(valType);

        var tUnconstrained = new GenericParameter("T0", (GenericParameterAttributes)0);
        var tClassAttr = new GenericParameter("T1", GenericParameterAttributes.ReferenceTypeConstraint);
        var tBaseClass = new GenericParameter("T2", (GenericParameterAttributes)0);
        tBaseClass.Constraints.Add(new GenericParameterConstraint(baseClass));
        var tIface = new GenericParameter("T3", (GenericParameterAttributes)0);
        tIface.Constraints.Add(new GenericParameterConstraint(iface));
        var tObj = new GenericParameter("T4", (GenericParameterAttributes)0);
        tObj.Constraints.Add(new GenericParameterConstraint(corlib.Object.ToTypeDefOrRef()));
        var tValueType = new GenericParameter("T5", (GenericParameterAttributes)0);
        tValueType.Constraints.Add(new GenericParameterConstraint(valType));

        Assert.False(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tUnconstrained, module.RuntimeContext));
        Assert.True(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tClassAttr, module.RuntimeContext));
        Assert.True(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tBaseClass, module.RuntimeContext));
        Assert.False(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tIface, module.RuntimeContext));
        Assert.False(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tObj, module.RuntimeContext));
        Assert.False(RuntimeHelperEmitter.IsReferenceConstrainedParameter(tValueType, module.RuntimeContext));
    }

    [Fact]
    public void OperandReader_AddressOf_ResolvesConstantOffsetArrayElementAddress()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            var module = new ModuleDefinition("AddrOfArrayTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var ops = new OperandReader(regs, null!, mem, null!, corlib);
            var arrLocal = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(corlib.Single)));
            regs.Set(Register.RCX, arrLocal);

            // lea rax, [rcx + 0x20 + 3*4] -> &arr[3]
            var ins = Assemble64(a =>
            {
                a.lea(rax, __[rcx + 0x20 + 12]);
                a.lea(rax, __[rcx + 0x20 + 5]); // unaligned offset must decline
            });

            var addr = Assert.IsType<AddressExpr>(ops.AddressOf(ins[0]));
            var elem = Assert.IsType<ArrayElementExpr>(addr.Target);
            Assert.Same(arrLocal, elem.Array);
            Assert.Equal(3, Assert.IsType<ConstExpr>(elem.Index).Value);

            Assert.IsNotType<AddressExpr>(ops.AddressOf(ins[1]));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void ScalarIdioms_Addps_HandlesStructChunkAndFullXmmZeroOrSpilledZero()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            var module = new ModuleDefinition("AddpsTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var vec3 = new TypeDefinition("UnityEngine", "Vector3",
                TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed,
                new TypeReference(module, corlib.CorLibScope, "System", "ValueType"));
            vec3.Fields.Add(new FieldDefinition("x", FieldAttributes.Public, corlib.Single));
            vec3.Fields.Add(new FieldDefinition("y", FieldAttributes.Public, corlib.Single));
            vec3.Fields.Add(new FieldDefinition("z", FieldAttributes.Public, corlib.Single));
            module.TopLevelTypes.Add(vec3);
            var vec3Sig = vec3.ToTypeSignature();

            var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var ops = new OperandReader(regs, null!, mem, null!, corlib);
            var writer = new OperandWriter(regs, null!, mem);
            using var image = new TestImage();
            var idioms = new ScalarIdioms(regs, ops, writer, corlib, new VirtualReader(image), mem);

            var arrLocal = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(vec3Sig)));
            var elem = new ArrayElementExpr(arrLocal, new ConstExpr(1, ValueKind.I4), vec3Sig);
            var yField = new FieldExpr(new AddressExpr(elem), vec3.Fields[1], corlib.Single);
            var zField = new FieldExpr(new AddressExpr(elem), vec3.Fields[2], corlib.Single);
            var pair = new PackedFloatsExpr(yField, zField, corlib.Single);
            regs.Set(Register.XMM1, pair);
            regs.Set(Register.XMM4, new FloatExpr(0, single: true, fullXmmZero: true));

            var ins = Assemble64(a => a.addps(xmm1, xmm4));
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            Assert.True(idioms.TryTranslate(ctx, ins[0]));
            var res = Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM1));
            Assert.IsType<BinaryExpr>(res.Lane0);
            Assert.IsType<BinaryExpr>(res.Lane1);

            // Also verify when xmm4 was spilled to a LocalExpr whose spill origin is FullXmmZero.
            var zeroLocal = regs.NewLocal(corlib.Single);
            var orig = new FloatExpr(0, single: true, fullXmmZero: true);
            typeof(RegisterTracker).GetMethod("RecordSpillOrigin",
                System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)
                ?.Invoke(regs, [zeroLocal, orig]);
            regs.Set(Register.XMM1, pair);
            regs.Set(Register.XMM4, new LocalExpr(zeroLocal));
            Assert.True(idioms.TryTranslate(ctx, ins[0]));
            Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM1));

            // Negative: an unproven scalar LocalExpr must decline addps rather than fabricating lane 1.
            var unknownLocal = regs.NewLocal(corlib.Single);
            regs.Set(Register.XMM1, pair);
            regs.Set(Register.XMM4, new LocalExpr(unknownLocal));
            Assert.False(idioms.TryTranslate(ctx, ins[0]));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_HoistedWin64InitFlagGuard_ElidesSingleAndPairedAndRejectsClobber()
    {
        const ulong flagVa = 0x180200000;
        const ulong otherFlagVa = 0x180200008;
        const ulong usageVa = 0x180210000;
        const ulong initVa = 0x180060000;

        static BlockGraph Build(IReadOnlyList<Instruction> ins, Func<ulong, RuntimeHelperKind> callKind)
        {
            var prevAbi = ArgumentLocations.Abi;
            try
            {
                ArgumentLocations.Abi = NativeAbi.Win64;
                using var image = new TestImage();
                var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
                ((Dictionary<ulong, MetadataUsage>)reg.MetadataUsages)[usageVa] = new MetadataUsage(usageVa, MetadataUsageKind.TypeInfo, 1);
                return new BlockGraph(ins, reg, helperKind: callKind);
            }
            finally
            {
                ArgumentLocations.Abi = prevAbi;
            }
        }

        RuntimeHelperKind KindOf(ulong va) => va == initVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown;

        // Single hoisted guard: movzx r8d, [flag]; movaps xmm9, xmm0; test r8b, r8b; jne skip; lea rcx, [usage]; call init; mov r8b, 1; mov [flag], r8b
        var singleHoisted = Assemble64(a =>
        {
            var skip = a.CreateLabel();
            a.AddInstruction(Instruction.Create(Code.Movzx_r32_rm8, Register.R8D, new MemoryOperand(Register.RIP, (long)flagVa)));
            a.movaps(xmm9, xmm0);
            a.test(r8b, r8b);
            a.jne(skip);
            a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)usageVa)));
            a.call(initVa);
            a.mov(r8b, 1);
            a.AddInstruction(Instruction.Create(Code.Mov_rm8_r8, new MemoryOperand(Register.RIP, (long)flagVa), Register.R8L));
            a.Label(ref skip);
            a.ret();
        });
        var gSingle = Build(singleHoisted, KindOf);
        Assert.True(gSingle.ElidedGuards >= 1);
        Assert.Contains(2, gSingle.Elided); // test r8b, r8b

        // Paired hoisted guard with an unrelated flag store interleaved between load and test.
        var pairedHoisted = Assemble64(a =>
        {
            var skip1 = a.CreateLabel();
            var skip2 = a.CreateLabel();
            a.AddInstruction(Instruction.Create(Code.Movzx_r32_rm8, Register.R8D, new MemoryOperand(Register.RIP, (long)flagVa)));
            a.AddInstruction(Instruction.Create(Code.Mov_rm8_imm8, new MemoryOperand(Register.RIP, (long)otherFlagVa), (byte)1));
            a.test(r8b, r8b);
            a.jne(skip1);
            a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)usageVa)));
            a.call(initVa);
            a.mov(r8b, 1);
            a.AddInstruction(Instruction.Create(Code.Mov_rm8_r8, new MemoryOperand(Register.RIP, (long)flagVa), Register.R8L));
            a.Label(ref skip1);
            a.test(r8b, r8b);
            a.jne(skip2);
            a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)usageVa)));
            a.call(initVa);
            a.AddInstruction(Instruction.Create(Code.Mov_rm8_imm8, new MemoryOperand(Register.RIP, (long)flagVa), (byte)1));
            a.Label(ref skip2);
            a.ret();
        });
        var gPaired = Build(pairedHoisted, KindOf);
        Assert.True(gPaired.ElidedGuards >= 2);

        // Negative: flagReg clobbered between movzx and test.
        var clobbered = Assemble64(a =>
        {
            var skip = a.CreateLabel();
            a.AddInstruction(Instruction.Create(Code.Movzx_r32_rm8, Register.R8D, new MemoryOperand(Register.RIP, (long)flagVa)));
            a.xor(r8d, r8d);
            a.test(r8b, r8b);
            a.jne(skip);
            a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)usageVa)));
            a.call(initVa);
            a.AddInstruction(Instruction.Create(Code.Mov_rm8_imm8, new MemoryOperand(Register.RIP, (long)flagVa), (byte)1));
            a.Label(ref skip);
            a.ret();
        });
        var gClobbered = Build(clobbered, KindOf);
        Assert.Equal(0, gClobbered.ElidedGuards);
    }

    [Fact]
    public void LiftedBodyRepair_DropDeadStackReadSpills_DropsUnreadAndOverwrittenButPreservesLiveRead()
    {
        var module = new ModuleDefinition("DeadStackTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var nativeType = new TypeReference(module, "Il2CppStudio.Native", "NativeIntrinsics");
        var asmMethod = new MemberReference(nativeType, "Asm", MethodSignature.CreateStatic(corlib.Int64, [corlib.String]));

        // Case 1: Dead (unread before ret) -> dropped to NOPs.
        var deadBody = new CilMethodBody();
        var vDead = new CilLocalVariable(corlib.Int64);
        deadBody.LocalVariables.Add(vDead);
        deadBody.Instructions.Add(CilOpCodes.Ldstr, "stack[0xFFFFFFFFFFFFFE60]");
        deadBody.Instructions.Add(CilOpCodes.Call, asmMethod);
        deadBody.Instructions.Add(CilOpCodes.Stloc_S, vDead);
        deadBody.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(1, LiftedBodyRepair.DropDeadStackReadSpills(deadBody));
        Assert.All(deadBody.Instructions.Take(3), i => Assert.Equal(CilCode.Nop, i.OpCode.Code));

        // Case 2: Overwritten on every path before any read -> dropped to NOPs.
        var overwrittenBody = new CilMethodBody();
        var vOv = new CilLocalVariable(corlib.Int64);
        overwrittenBody.LocalVariables.Add(vOv);
        overwrittenBody.Instructions.Add(CilOpCodes.Ldstr, "stack[0x10]");
        overwrittenBody.Instructions.Add(CilOpCodes.Call, asmMethod);
        overwrittenBody.Instructions.Add(CilOpCodes.Stloc_0);
        overwrittenBody.Instructions.Add(CilOpCodes.Ldc_I8, 42L);
        overwrittenBody.Instructions.Add(CilOpCodes.Stloc_0);
        overwrittenBody.Instructions.Add(CilOpCodes.Ldloc_0);
        overwrittenBody.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(1, LiftedBodyRepair.DropDeadStackReadSpills(overwrittenBody));
        Assert.All(overwrittenBody.Instructions.Take(3), i => Assert.Equal(CilCode.Nop, i.OpCode.Code));

        // Case 3: Read on a reachable branch -> PRESERVED verbatim.
        var liveBody = new CilMethodBody();
        var vLive = new CilLocalVariable(corlib.Int64);
        liveBody.LocalVariables.Add(vLive);
        liveBody.Instructions.Add(CilOpCodes.Ldstr, "stack[0x10]");
        liveBody.Instructions.Add(CilOpCodes.Call, asmMethod);
        liveBody.Instructions.Add(CilOpCodes.Stloc_S, vLive);
        var readLabel = new CilInstructionLabel();
        liveBody.Instructions.Add(CilOpCodes.Ldarg_0);
        liveBody.Instructions.Add(CilOpCodes.Brtrue, readLabel);
        liveBody.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        liveBody.Instructions.Add(CilOpCodes.Ret);
        var readIns = liveBody.Instructions.Add(CilOpCodes.Ldloc_S, vLive);
        readLabel.Instruction = readIns;
        liveBody.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, LiftedBodyRepair.DropDeadStackReadSpills(liveBody));
        Assert.Equal(CilCode.Ldstr, liveBody.Instructions[0].OpCode.Code);
        Assert.Equal(CilCode.Call, liveBody.Instructions[1].OpCode.Code);
        Assert.Equal(CilCode.Stloc_S, liveBody.Instructions[2].OpCode.Code);
    }

    [Fact]
    public void RegisterTracker_CorrelatedKlassJoin_ReattachesToJoinedObjectAndValidatesDeferred()
    {
        var module = new ModuleDefinition("CorrelatedKlassTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var tmpText = new TypeDefinition("TMPro", "TMP_Text", TypeAttributes.Public | TypeAttributes.Class, corlib.Object.ToTypeDefOrRef());
        var owner = new TypeDefinition("", "Owner", TypeAttributes.Public | TypeAttributes.Class, corlib.Object.ToTypeDefOrRef());
        var f1 = new FieldDefinition("questionText1", FieldAttributes.Public, tmpText.ToTypeSignature());
        var f2 = new FieldDefinition("questionText2", FieldAttributes.Public, tmpText.ToTypeSignature());
        owner.Fields.Add(f1);
        owner.Fields.Add(f2);
        var hostMethod = new MethodDefinition("Run", MethodAttributes.Public, MethodSignature.CreateInstance(corlib.Void));
        owner.Methods.Add(hostMethod);
        module.TopLevelTypes.Add(tmpText);
        module.TopLevelTypes.Add(owner);
        var intrinsics = StubAssemblyBuilder.CreateIntrinsics(module);

        // Positive (deferred pass 1: pred1 only -> correlated join binds R9 to V_rcx->klass; pred2 matches).
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { AllowDeferredJoins = true };
            var thisArg = new ArgExpr(hostMethod.Parameters.ThisParameter!, owner.ToTypeSignature());
            var fe1 = new FieldExpr(thisArg, f1, tmpText.ToTypeSignature());
            var fe2 = new FieldExpr(thisArg, f2, tmpText.ToTypeSignature());

            var pred1 = new NativeBlock { Va = 0x180001000, IsEntryReachable = true };
            var pred2 = new NativeBlock { Va = 0x180001020, IsEntryReachable = true };
            var join = new NativeBlock { Va = 0x180001040, IsEntryReachable = true };
            pred1.LiveOut.UnionWith([Register.RCX, Register.R9]);
            pred2.LiveOut.UnionWith([Register.RCX, Register.R9]);
            join.LiveIn.UnionWith([Register.RCX, Register.R9]);
            pred1.Successors.Add(join);
            pred2.Successors.Add(join);
            join.Predecessors.AddRange([pred1, pred2]);

            regs.EnterBlock(pred1, isEntry: true);
            regs.Set(Register.RCX, fe1);
            regs.Set(Register.R9, new MarkerExpr(MarkerKind.Klass, 42, "fe1->klass", fe1));
            regs.SpillLiveOut(new EmitContext(body.Instructions, module, intrinsics), pred1);

            // Enter join before pred2 is lifted (deferred correlated klass!).
            regs.EnterBlock(join, isEntry: false);
            var joinedKlass = Assert.IsType<MarkerExpr>(regs.Get(Register.R9));
            Assert.Equal(MarkerKind.Klass, joinedKlass.Marker);
            Assert.Equal(42, joinedKlass.Index);
            Assert.IsType<LocalExpr>(joinedKlass.Base);

            // Lift pred2 with matching class typedef and correlated object fe2.
            regs.EnterBlock(pred2, isEntry: true);
            regs.Set(Register.RCX, fe2);
            regs.Set(Register.R9, new MarkerExpr(MarkerKind.Klass, 42, "fe2->klass", fe2));
            regs.SpillLiveOut(new EmitContext(body.Instructions, module, intrinsics), pred2);

            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.True(regs.ValidateDeferredJoins(rejected: rejected));
            Assert.Empty(rejected);
        }

        // Negative: pred2 has a DIFFERENT class typedef index -> ValidateDeferredJoins must reject (join, R9).
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { AllowDeferredJoins = true };
            var thisArg = new ArgExpr(hostMethod.Parameters.ThisParameter!, owner.ToTypeSignature());
            var fe1 = new FieldExpr(thisArg, f1, tmpText.ToTypeSignature());
            var fe2 = new FieldExpr(thisArg, f2, tmpText.ToTypeSignature());

            var pred1 = new NativeBlock { Va = 0x180002000, IsEntryReachable = true };
            var pred2 = new NativeBlock { Va = 0x180002020, IsEntryReachable = true };
            var join = new NativeBlock { Va = 0x180002040, IsEntryReachable = true };
            pred1.LiveOut.UnionWith([Register.RCX, Register.R9]);
            pred2.LiveOut.UnionWith([Register.RCX, Register.R9]);
            join.LiveIn.UnionWith([Register.RCX, Register.R9]);
            pred1.Successors.Add(join);
            pred2.Successors.Add(join);
            join.Predecessors.AddRange([pred1, pred2]);

            regs.EnterBlock(pred1, isEntry: true);
            regs.Set(Register.RCX, fe1);
            regs.Set(Register.R9, new MarkerExpr(MarkerKind.Klass, 42, "fe1->klass", fe1));
            regs.SpillLiveOut(new EmitContext(body.Instructions, module, intrinsics), pred1);

            regs.EnterBlock(join, isEntry: false);

            regs.EnterBlock(pred2, isEntry: true);
            regs.Set(Register.RCX, fe2);
            regs.Set(Register.R9, new MarkerExpr(MarkerKind.Klass, 99, "fe2->klass", fe2));
            regs.SpillLiveOut(new EmitContext(body.Instructions, module, intrinsics), pred2);

            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.False(regs.ValidateDeferredJoins(rejected: rejected));
            Assert.Contains(new RegisterTracker.DeferredJoinSite(join.Va, Register.R9), rejected);
        }
    }

    private sealed class TestImage : IBinaryImage
    {
        public string Path => "empty.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => BaseVa;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
