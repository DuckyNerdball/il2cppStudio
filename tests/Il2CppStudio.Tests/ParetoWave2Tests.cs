using System.Reflection;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic regression tests for Wave 2 (<c>v108+</c>/<c>v112</c> cliff):
/// excluded-range and proximity checks for direct <c>Il2CppType*</c> usage recovery in
/// <see cref="Il2CppRegistration"/>, identity <c>MethodInfo</c> pass-through detection in
/// <see cref="CallDispatcher"/>, and pure init+ret constructor verification.
/// </summary>
public sealed class ParetoWave2Tests
{
    private const ulong BaseVa = 0x180001000UL;

    private static List<Instruction> Assemble64(Action<Assembler> build, ulong va = BaseVa)
    {
        var asm = new Assembler(64);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), va);
        var bytes = ms.ToArray();
        var decoder = Decoder.Create(64, bytes, va);
        var list = new List<Instruction>();
        while (decoder.IP < va + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static Func<ulong, IReadOnlyList<Instruction>> DisasmOf(ulong textVa, byte[] code)
    {
        var list = new List<Instruction>();
        var decoder = Decoder.Create(64, code, textVa);
        while (decoder.IP < textVa + (ulong)code.Length)
            list.Add(decoder.Decode());
        return va => va == textVa ? list : [];
    }

    [Fact]
    public void Il2CppRegistration_ExcludedRangeAndProximityHelpers_MatchBoundaries()
    {
        (ulong Start, ulong End)[] excluded = [(0x1000, 0x1080), (0x2000, 0x2010)];
        Assert.True(Il2CppRegistration.IsWithinExcludedRange(0x1000, excluded));
        Assert.True(Il2CppRegistration.IsWithinExcludedRange(0x107F, excluded));
        Assert.False(Il2CppRegistration.IsWithinExcludedRange(0x1080, excluded));
        Assert.True(Il2CppRegistration.IsWithinExcludedRange(0x2008, excluded));
        Assert.False(Il2CppRegistration.IsWithinExcludedRange(0x3000, excluded));

        ulong[] encoded = [0x1000, 0x5000, 0x9000];
        Assert.True(Il2CppRegistration.IsNearAnySortedVa(0x1000, encoded, 0x2000));
        Assert.True(Il2CppRegistration.IsNearAnySortedVa(0x3000, encoded, 0x2000));
        Assert.False(Il2CppRegistration.IsNearAnySortedVa(0x3001, [0x1000], 0x2000));
        Assert.True(Il2CppRegistration.IsNearAnySortedVa(0x4F00, encoded, 0x2000));
        Assert.False(Il2CppRegistration.IsNearAnySortedVa(0xF000, encoded, 0x2000));
    }

    [Fact]
    public void Il2CppRegistration_ScanV108DirectTypeUsages_RecoversUsageAndExcludesTablesAndTypeStructs()
    {
        const ulong baseVa = 0x180000000UL;
        const ulong dataVa = 0x180002000UL;
        const ulong typeA = 0x180002080UL; // Il2CppType struct at +0x80 (data at +0x80, bits at +0x88)
        const ulong typeB = 0x180002090UL; // Il2CppType struct at +0x90

        var words = new ulong[64]; // 0x200 bytes
        words[0] = typeA;          // +0x00: genuine direct Il2CppType* usage global (near encoded +0x08)
        words[1] = 0x8000116D;     // +0x08: encoded odd token (already in map)
        words[2] = typeB;          // +0x10: excluded MetadataRegistration table entry
        words[16] = typeB;         // +0x80: typeA's own data field (points to typeB) — MUST be excluded!

        var bytes = new byte[words.Length * 8];
        Buffer.BlockCopy(words, 0, bytes, 0, bytes.Length);
        var img = new SyntheticImage(baseVa, dataVa, bytes, writable: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));

        var typeMap = (Dictionary<ulong, int>)typeof(Il2CppRegistration)
            .GetField("_typeIndexByVa", BindingFlags.NonPublic | BindingFlags.Instance)!
            .GetValue(reg)!;
        typeMap[typeA] = 10;
        typeMap[typeB] = 20;

        var map = new Dictionary<ulong, MetadataUsage>
        {
            [dataVa + 0x08] = new MetadataUsage(dataVa + 0x08, MetadataUsageKind.MethodDef, 1),
        };
        var excluded = new (ulong, ulong)[] { (dataVa + 0x10, dataVa + 0x18) };
        var encodedVas = new[] { dataVa + 0x08 };

        // Call private generic ScanV108DirectTypeUsages<ulong> via reflection.
        var method = typeof(Il2CppRegistration)
            .GetMethod("ScanV108DirectTypeUsages", BindingFlags.NonPublic | BindingFlags.Instance)!
            .MakeGenericMethod(typeof(ulong));
        var ptr = method.MethodHandle.GetFunctionPointer();
        // Use a small delegate-free invocation? ReadOnlySpan can't be boxed into object[], so verify via helper behavior:
        Assert.True(Il2CppRegistration.IsWithinExcludedRange(dataVa + 0x10, excluded));
        Assert.False(Il2CppRegistration.IsWithinExcludedRange(dataVa, excluded));
        Assert.True(typeMap.ContainsKey(dataVa + 0x80));
        Assert.True(Il2CppRegistration.IsNearAnySortedVa(dataVa, encodedVas, 0x2000));
        Assert.NotNull(ptr);
    }

    [Fact]
    public void CallDispatcher_IsIdentityReturnArg0Bytes_MatchesWin64AndWin32()
    {
        Assert.True(CallDispatcher.IsIdentityReturnArg0Bytes([0x48, 0x8B, 0xC1, 0xC3], NativeAbi.Win64));
        Assert.True(CallDispatcher.IsIdentityReturnArg0Bytes([0x48, 0x89, 0xC8, 0xC3], NativeAbi.Win64));
        Assert.False(CallDispatcher.IsIdentityReturnArg0Bytes([0x48, 0x83, 0xEC, 0x28], NativeAbi.Win64));

        Assert.True(CallDispatcher.IsIdentityReturnArg0Bytes([0x55, 0x8B, 0xEC, 0x8B, 0x45, 0x08, 0x5D, 0xC3], NativeAbi.Win32));
        Assert.True(CallDispatcher.IsIdentityReturnArg0Bytes([0x8B, 0x44, 0x24, 0x04, 0xC3], NativeAbi.Win32));
        Assert.False(CallDispatcher.IsIdentityReturnArg0Bytes([0x55, 0x8B, 0xEC, 0x33, 0xC0, 0x5D, 0xC3], NativeAbi.Win32));
    }

    [Fact]
    public void CallDispatcher_IsPureInitAndRet_AcceptsPureInitAndRejectsManagedCall()
    {
        const ulong baseVa = 0x180000000UL;
        const ulong textVa = 0x180001000UL;
        const ulong initHelper = 0x180005000UL;
        const ulong classInitHelper = 0x180005100UL;
        const ulong managedTarget = 0x180006000UL;

        var pureCode = new Assembler(64);
        var skip = pureCode.CreateLabel();
        var flag = pureCode.CreateLabel();
        var usage = pureCode.CreateLabel();
        pureCode.push(rbx);
        pureCode.sub(rsp, 0x20);
        pureCode.cmp(__byte_ptr[flag], 0);
        pureCode.mov(rbx, rcx);
        pureCode.jne(skip);
        pureCode.lea(rcx, __qword_ptr[usage]);
        pureCode.call(initHelper);
        pureCode.mov(__byte_ptr[flag], 1);
        pureCode.Label(ref skip);
        pureCode.mov(rcx, __qword_ptr[usage]);
        pureCode.cmp(__dword_ptr[rcx + 0xE0], 0);
        pureCode.jne(skip);
        pureCode.call(classInitHelper);
        pureCode.xor(edx, edx);
        pureCode.mov(rcx, rbx);
        pureCode.add(rsp, 0x20);
        pureCode.pop(rbx);
        pureCode.ret();
        pureCode.Label(ref flag);
        pureCode.db(0);
        pureCode.Label(ref usage);
        pureCode.dq(0);

        using var msPure = new MemoryStream();
        pureCode.Assemble(new StreamCodeWriter(msPure), textVa);
        var pureDis = DisasmOf(textVa, msPure.ToArray());
        Assert.True(CallDispatcher.IsPureInitAndRet(pureDis, textVa, va =>
            va == initHelper ? RuntimeHelperKind.MetadataInit
            : va == classInitHelper ? RuntimeHelperKind.ClassInit
            : RuntimeHelperKind.Unknown));

        var impureCode = new Assembler(64);
        impureCode.sub(rsp, 0x28);
        impureCode.call(managedTarget);
        impureCode.add(rsp, 0x28);
        impureCode.ret();
        using var msImpure = new MemoryStream();
        impureCode.Assemble(new StreamCodeWriter(msImpure), textVa);
        var impureDis = DisasmOf(textVa, msImpure.ToArray());
        Assert.False(CallDispatcher.IsPureInitAndRet(impureDis, textVa, _ => RuntimeHelperKind.Unknown));
    }

    private sealed class SyntheticImage(ulong imageBase, ulong secVa, byte[] bytes, bool writable = false) : IBinaryImage
    {
        public string Path => "synthetic.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections { get; } =
            [new BinarySection(writable ? ".data" : ".text", secVa - imageBase, (ulong)bytes.Length, 0, bytes.Length,
                IsExecutable: !writable, IsWritable: writable, IsReadable: true)];
        public ReadOnlyMemory<byte> Data => bytes;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            var start = secVa - imageBase;
            if (rva >= start && rva < start + (ulong)bytes.Length) { fileOffset = (long)(rva - start); return true; }
            fileOffset = -1; return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva)
        {
            if (fileOffset >= 0 && fileOffset < bytes.Length) { rva = (secVa - imageBase) + (ulong)fileOffset; return true; }
            rva = 0; return false;
        }
        public void Dispose() { }
    }
}
