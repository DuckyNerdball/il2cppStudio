using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Win32Wave3Tests
{
    private const ulong BaseVa = 0x10001000;
    private const uint GlobalClassVa = 0x1130DBF8;
    private const ulong ClassInitHelperVa = 0x1010A1F0;
    private const ulong RaiseCastVa = 0x101093C0;
    private const ulong DestroyVa = 0x10200000;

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
        Func<ulong, RuntimeHelperKind>? helperKind = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, helperKind: helperKind, returnReg: Register.RAX);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ClassInitGuard_Gap4WithReload_IsElidedCleanly()
    {
        var ins = Assemble32(a =>
        {
            var skip = a.CreateLabel();
            a.mov(eax, __dword_ptr[GlobalClassVa]);
            a.cmp(__dword_ptr[eax + 0x74], 0);
            a.jne(skip);
            a.push(eax);
            a.call(ClassInitHelperVa);
            a.mov(eax, __dword_ptr[GlobalClassVa]);
            a.add(esp, 4);
            a.Label(ref skip);
            a.mov(eax, __dword_ptr[eax + 0x5C]);
            a.ret();
        });

        var graph = MakeWin32Graph(ins, helperKind: va => va == ClassInitHelperVa ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown);
        // cmp(1), jne(2), push(3), call(4), mov reload(5), add esp,4(6) must all be elided.
        for (var k = 1; k <= 6; k++)
            Assert.Contains(k, graph.Elided);
        Assert.DoesNotContain(7, graph.Elided);
    }

    [Fact]
    public void Win32TrapTarget_RecognizesExceptionCallWithoutTrailingInt3()
    {
        var ins = Assemble32(a =>
        {
            var trap = a.CreateLabel();
            a.test(esi, esi);
            a.je(trap);
            a.mov(eax, 1);
            a.ret();
            a.Label(ref trap);
            a.push(edx);
            a.push(esi);
            a.call(RaiseCastVa);
            // Trailing `xchg ax, ax` alignment padding (not int3)
            a.nop();
        });

        var graph = MakeWin32Graph(ins, helperKind: va => va == RaiseCastVa ? RuntimeHelperKind.Raise : RuntimeHelperKind.Unknown);
        // The je to trap must NOT split the entry block.
        Assert.Single(graph.Blocks, b => !b.IsTrap && !b.IsPadding);
    }

    [Fact]
    public void Win32ArrayCursorRecovery_LiftsSpilledForeachReadLoop_AndRejectsMutatedCursor()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave3Cursor", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            var good = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.Label(ref header);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.mov(__dword_ptr[ebp - 4], eax);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
            });

            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var graph = new BlockGraph(good, reg, returnReg: Register.RAX);
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var recovery = new Win32ArrayCursorRecovery(graph, regs, mem);

            var leaIns = good.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.True(recovery.TryIntercept(ctx, leaIns));
            var readIns = good.First(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.MemoryBase == Register.EAX && i.MemoryDisplacement32 == 0);
            Assert.True(recovery.TryRead(readIns, out var elem));
            Assert.IsType<ArrayElementExpr>(elem);

            // Reject loop that writes through [cursorReg].
            var bad = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.Label(ref header);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(__dword_ptr[eax], 0);   // mutation through cursor -> reject
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(eax, 4);
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
            });
            var badGraph = new BlockGraph(bad, reg, returnReg: Register.RAX);
            var badRecovery = new Win32ArrayCursorRecovery(badGraph, regs, mem);
            var badLea = bad.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.False(badRecovery.TryIntercept(ctx, badLea));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void PackedLanesExpr_CoversWholeValue_VsPaddingGap()
    {
        var lanes = new PackedLanesExpr([
            new PackedLane(0, 1, new ConstExpr(1, ValueKind.I4)),
            new PackedLane(4, 4, new FloatExpr(0.5f, false)),
            new PackedLane(8, 4, new FloatExpr(1.0f, false)),
            new PackedLane(12, 4, new FloatExpr(0.8f, false)),
        ], totalSize: 16);
        Assert.False(lanes.CoversWholeValue());
        Assert.Equal(4, lanes.Parts.Count);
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
