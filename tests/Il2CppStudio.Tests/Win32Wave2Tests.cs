using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Win32Wave2Tests
{
    private const ulong BaseVa = 0x10001000;
    private const uint FlagVa = 0x11350000;
    private const ulong MetadataInitVa = 0x1010A500;
    private const ulong TargetVa = 0x103DAF60;
    private const ulong SretTargetVa = 0x10674710;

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
        IReadOnlySet<ulong>? usageVas = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            if (usageVas is not null)
            {
                var idx = 0;
                var map = (Dictionary<ulong, MetadataUsage>)reg.MetadataUsages;
                foreach (var va in usageVas)
                    map[va] = new MetadataUsage(va, MetadataUsageKind.TypeInfo, idx++);
            }
            return new BlockGraph(ins, reg, helperKind: helperKind, returnReg: Register.RAX);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32DummySlotPush_MatchesPrologueAndOverwrittenEspSlot_AndRejectsRealPush()
    {
        var ins = Assemble32(a =>
        {
            a.push(ebp);
            a.mov(ebp, esp);
            a.push(ecx);                        // idx 2: prologue dummy push -> TRUE
            a.mov(eax, 1);
            a.push(ecx);                        // idx 4: overwritten by movss [esp], xmm0 -> TRUE
            a.movss(__dword_ptr[esp], xmm0);
            a.push(edx);                        // idx 6: real push (read by call without [esp] overwrite) -> FALSE
            a.call(TargetVa);
            a.pop(ebp);
            a.ret();
        });

        var prevAbi = ArgumentLocations.Abi;
        try
        {
            var graph = MakeWin32Graph(ins);
            ArgumentLocations.Abi = NativeAbi.Win32;
            Assert.True(graph.IsWin32DummySlotPush(2));
            Assert.True(graph.IsWin32DummySlotPush(4));
            Assert.False(graph.IsWin32DummySlotPush(6));
            // Dummy pushes must not mark RCX live-in on entry block.
            Assert.DoesNotContain(Register.RCX, graph.Blocks[0].LiveIn);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ForwardingWrapper_VerbatimStackArgs_RecognizedAndMutatedRejected()
    {
        var good = Assemble32(a =>
        {
            a.push(ebp);
            a.mov(ebp, esp);
            a.push(__dword_ptr[ebp + 0x28]);
            a.movups(xmm0, __xmmword_ptr[ebp + 0x18]);
            a.sub(esp, 0x10);
            a.mov(eax, esp);
            a.sub(esp, 0x0C);
            a.mov(ecx, esp);
            a.push(__dword_ptr[ebp + 0x08]);
            a.movups(__xmmword_ptr[eax], xmm0);
            a.mov(eax, __dword_ptr[ebp + 0x14]);
            a.movq(xmm0, __qword_ptr[ebp + 0x0C]);
            a.movq(__qword_ptr[ecx], xmm0);
            a.mov(__dword_ptr[ecx + 8], eax);
            a.call(TargetVa);
            a.add(esp, 0x24);
            a.pop(ebp);
            a.ret();
        });
        Assert.True(InlineCopyMatcher.IsWin32ForwardingWrapper(good, BaseVa, BaseVa + 0x100, out var target));
        Assert.Equal(TargetVa, target);

        var badMutated = Assemble32(a =>
        {
            a.push(ebp);
            a.mov(ebp, esp);
            a.mov(eax, __dword_ptr[ebp + 0x08]);
            a.add(eax, 1);                      // mutates arg -> reject
            a.push(eax);
            a.call(TargetVa);
            a.add(esp, 4);
            a.pop(ebp);
            a.ret();
        });
        Assert.False(InlineCopyMatcher.IsWin32ForwardingWrapper(badMutated, BaseVa, BaseVa + 0x100, out _));
    }

    [Fact]
    public void Win32ForwardingWrapper_StructReturnBuffer_Recognized()
    {
        var sret = Assemble32(a =>
        {
            a.push(ebp);
            a.mov(ebp, esp);
            a.sub(esp, 0x10);
            a.lea(eax, __dword_ptr[ebp - 0x10]);
            a.push(__dword_ptr[ebp + 0x10]);
            a.push(__dword_ptr[ebp + 0x0C]);
            a.push(eax);
            a.call(SretTargetVa);
            a.add(esp, 0x0C);
            a.movups(xmm0, __xmmword_ptr[eax]);
            a.mov(eax, __dword_ptr[ebp + 0x08]);
            a.movups(__xmmword_ptr[eax], xmm0);
            a.mov(esp, ebp);
            a.pop(ebp);
            a.ret();
        });
        Assert.True(InlineCopyMatcher.IsWin32ForwardingWrapper(sret, BaseVa, BaseVa + 0x100, out var target));
        Assert.Equal(SretTargetVa, target);
    }

    [Fact]
    public void Win32LongMetadataInitGuard_Exceeding64Instructions_IsElidedCleanly()
    {
        var usageVas = new HashSet<ulong>();
        for (var k = 0; k < 24; k++)
            usageVas.Add(0x11400000UL + (ulong)(k * 4));

        var ins = Assemble32(a =>
        {
            var skip = a.CreateLabel();
            a.cmp(__byte_ptr[FlagVa], 0);
            a.jne(skip);
            foreach (var uva in usageVas)
            {
                a.push((uint)uva);
                a.call(MetadataInitVa);
                a.add(esp, 4);
            }
            a.mov(__byte_ptr[FlagVa], 1);
            a.Label(ref skip);
            a.xor(eax, eax);
            a.ret();
        });

        Assert.True(ins.Count > 70);
        var graph = MakeWin32Graph(
            ins,
            helperKind: va => va == MetadataInitVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown,
            usageVas: usageVas);

        var skipIdx = ins.ToList().FindIndex(i => i.Mnemonic == Mnemonic.Xor);
        Assert.True(skipIdx > 70);
        for (var k = 0; k < skipIdx; k++)
            Assert.Contains(k, graph.Elided);
        Assert.DoesNotContain(skipIdx, graph.Elided);
    }

    [Fact]
    public void TryCanonicalAlias_TransformSetParent_ResolvesToSetParent()
    {
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.Transform", "SetParent", "set_parentInternal", out var canon1));
        Assert.Equal("SetParent", canon1);
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.Transform", "set_parentInternal", "SetParent", out var canon2));
        Assert.Equal("SetParent", canon2);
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
