using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Win32Wave1Tests
{
    private const ulong BaseVa = 0x10001000;
    private const uint TypeInfoVa = 0x1129D6A0;
    private const uint GlobalClassVa = 0x1130DBF8;
    private const ulong ClassInitHelperVa = 0x1010A1F0;
    private const ulong RaiseCastVa = 0x101093C0;

    private static IReadOnlyList<Instruction> Assemble32(Action<Assembler> build)
    {
        var asm = new Assembler(32);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var bytes = stream.ToArray();
        var decoder = Decoder.Create(32, bytes, BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static BlockGraph MakeWin32Graph(
        IReadOnlyList<Instruction> ins,
        Func<ulong, RuntimeHelperKind>? helperKind = null,
        Func<ulong, MetadataUsage?>? tryGetUsage = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(
                ins,
                reg,
                helperKind: helperKind,
                returnReg: Register.RAX,
                tryGetUsage: tryGetUsage ?? (va =>
                    va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 77) : null),
                typeHierarchyOffset: 0x64,
                typeHierarchyDepthOffset: 0xB8);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void MemoryResolver_PointerWidthAwareTypeHierarchyOffsets()
    {
        Assert.Equal(0x64UL, MemoryResolver.TypeHierarchyOffsetFor(4, 31));
        Assert.Equal(0x54UL, MemoryResolver.TypeHierarchyOffsetFor(4, 108));
        Assert.Equal(0x58UL, MemoryResolver.TypeHierarchyOffsetFor(4, 20));
        Assert.Equal(0xB8UL, MemoryResolver.TypeHierarchyDepthOffsetFor(4, 31, hasTypeObjectField: false));
        Assert.Equal(0xB0UL, MemoryResolver.TypeHierarchyDepthOffsetFor(4, 24, hasTypeObjectField: false));

        Assert.Equal(0xC8UL, MemoryResolver.TypeHierarchyOffsetFor(8, 31));
        Assert.Equal(0xA8UL, MemoryResolver.TypeHierarchyOffsetFor(8, 108));
        Assert.Equal(0x130UL, MemoryResolver.TypeHierarchyDepthOffsetFor(8, 31, hasTypeObjectField: false));
        Assert.Equal(0x128UL, MemoryResolver.TypeHierarchyDepthOffsetFor(8, 108, hasTypeObjectField: false));
    }

    [Fact]
    public void Win32InlinedCastClass_MatchesMsvcHierarchyCore_AndElidesTrapBranch()
    {
        var ins = Assemble32(a =>
        {
            var trap = a.CreateLabel();
            a.mov(esi, __dword_ptr[TypeInfoVa]);
            a.mov(eax, __dword_ptr[edx]);
            a.mov(cl, __byte_ptr[eax + 0xB8]);
            a.cmp(cl, __byte_ptr[esi + 0xB8]);
            a.jb(trap);
            a.movzx(ecx, __byte_ptr[esi + 0xB8]);
            a.mov(eax, __dword_ptr[eax + 0x64]);
            a.cmp(__dword_ptr[eax + ecx * 4 - 4], esi);
            a.jne(trap);
            a.mov(__byte_ptr[edx + 0x5D], 1);
            a.mov(eax, 0);
            a.ret();
            a.Label(ref trap);
            a.push(esi);
            a.push(edx);
            a.call(RaiseCastVa);
            a.int3();
        });

        var graph = MakeWin32Graph(ins, helperKind: va => va == RaiseCastVa ? RuntimeHelperKind.Raise : RuntimeHelperKind.Unknown);
        var jneIdx = ins.ToList().FindIndex(i => i.Mnemonic == Mnemonic.Jne);
        Assert.True(jneIdx >= 0);
        Assert.True(graph.TypeTestCasts.TryGetValue(jneIdx, out var cast));
        Assert.Equal(Register.RDX, cast.Object);
        Assert.Equal(77, cast.Target.Index);
        Assert.Equal(-1, cast.CaptureIndex);

        // Entire hierarchy check (and now-dead klass load) should be elided.
        for (var k = 1; k < jneIdx; k++)
            Assert.Contains(k, graph.Elided);

        // The cast branch must NOT split the block containing the field store.
        var entry = graph.Blocks[0];
        var storeIdx = ins.ToList().FindIndex(i => i.Mnemonic == Mnemonic.Mov && i.MemoryDisplacement32 == 0x5D);
        Assert.True(storeIdx >= entry.Start && storeIdx < entry.End);
    }

    [Fact]
    public void InlineClassInitGuard_WithInterleavedInstructions_ElidesGuardAndDeadGlobalLoad()
    {
        var ins = Assemble32(a =>
        {
            var skip = a.CreateLabel();
            a.mov(eax, __dword_ptr[GlobalClassVa]);
            a.cmp(__dword_ptr[eax + 0x74], 0);
            a.mov(esi, __dword_ptr[TypeInfoVa]);   // interleaved non-flag-clobbering load
            a.push(edi);                           // interleaved push
            a.jne(skip);
            a.push(eax);
            a.call(ClassInitHelperVa);
            a.add(esp, 4);
            a.Label(ref skip);
            a.push(0);
            a.call(0x10A08E40);                    // clobbers EAX before any later read
            a.ret();
        });

        var graph = MakeWin32Graph(ins, helperKind: va => va == ClassInitHelperVa ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown);
        // mov eax,[global], cmp, jne, push eax, call, add esp,4 all elided
        Assert.Contains(0, graph.Elided);
        Assert.Contains(1, graph.Elided);
        Assert.Contains(4, graph.Elided);
        Assert.Contains(5, graph.Elided);
        Assert.Contains(6, graph.Elided);
        Assert.Contains(7, graph.Elided);
        // Interleaved instructions must stay intact
        Assert.DoesNotContain(2, graph.Elided);
        Assert.DoesNotContain(3, graph.Elided);
    }

    [Fact]
    public void Win32SehFsZeroWrite_IsElidedCleanly()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture32();
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var arith = new InstructionTranslators(regs, reader, writer, module.CorLibTypeFactory);
            // mov dword ptr fs:[0], ecx  (64 89 0D 00 00 00 00)
            var decoder = Decoder.Create(32, new ByteArrayCodeReader([0x64, 0x89, 0x0D, 0x00, 0x00, 0x00, 0x00]));
            decoder.Decode(out var ins);
            Assert.True(arith.Translate(ctx, ins));
            Assert.Equal(0, writer.Fallbacks);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ProloguePushEcx_TreatedAsStackAllocationWithoutNativeResidue()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture32();
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            regs.RspDelta = 0;
            var arith = new InstructionTranslators(regs, reader, writer, module.CorLibTypeFactory);
            var insList = Assemble32(a =>
            {
                a.push(ebp);
                a.mov(ebp, esp);
                a.push(ecx);
            });
            foreach (var ins in insList)
                Assert.True(arith.Translate(ctx, ins));
            Assert.Equal(8, regs.RspDelta);
            Assert.Null(regs.GetSlot(regs.SlotKey(0)));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void IsWin32IsInstInstructions_RecognizesIsInstBodyAndRejectsTrapOrNonFrameStore()
    {
        var good = Assemble32(a =>
        {
            var retNull = a.CreateLabel();
            var retObj = a.CreateLabel();
            a.push(ebp);
            a.mov(ebp, esp);
            a.push(ebx);
            a.push(esi);
            a.mov(esi, __dword_ptr[ebp + 8]);
            a.push(edi);
            a.test(esi, esi);
            a.je(retNull);
            a.mov(ebx, __dword_ptr[esi]);
            a.mov(edi, __dword_ptr[ebp + 0xC]);
            a.push(ebx);
            a.push(edi);
            a.call(0x1013E100);
            a.add(esp, 8);
            a.test(al, al);
            a.jne(retObj);
            a.Label(ref retNull);
            a.xor(eax, eax);
            a.Label(ref retObj);
            a.pop(edi);
            a.pop(esi);
            a.pop(ebx);
            a.pop(ebp);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.IsWin32IsInstInstructions(good));

        var withTrap = Assemble32(a =>
        {
            var retNull = a.CreateLabel();
            var retObj = a.CreateLabel();
            a.push(ebp);
            a.mov(ebp, esp);
            a.push(ebx);
            a.push(esi);
            a.mov(esi, __dword_ptr[ebp + 8]);
            a.push(edi);
            a.test(esi, esi);
            a.je(retNull);
            a.mov(ebx, __dword_ptr[esi]);
            a.mov(edi, __dword_ptr[ebp + 0xC]);
            a.push(ebx);
            a.push(edi);
            a.call(0x1013E100);
            a.add(esp, 8);
            a.test(al, al);
            a.jne(retObj);
            a.Label(ref retNull);
            a.xor(eax, eax);
            a.Label(ref retObj);
            a.pop(edi);
            a.pop(esi);
            a.pop(ebx);
            a.pop(ebp);
            a.ret();
            a.int3();
        });
        Assert.False(RuntimeHelperMap.IsWin32IsInstInstructions(withTrap));
    }

    private static (ModuleDefinition Module, CilMethodBody Body, RegisterTracker Regs,
        OperandReader Reader, OperandWriter Writer, EmitContext Ctx) NewFixture32()
    {
        var module = new ModuleDefinition("Win32Wave1", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory) { RspDelta = 16 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, module.CorLibTypeFactory);
        var writer = new OperandWriter(regs, slots, null!);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        return (module, body, regs, reader, writer, ctx);
    }

    private sealed class TestImage32 : IBinaryImage
    {
        public string Path => "empty32.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X86;
        public bool Is64Bit => false;
        public ulong ImageBase => 0x10000000;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
