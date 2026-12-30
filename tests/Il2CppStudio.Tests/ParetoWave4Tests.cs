using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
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
