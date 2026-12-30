using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using Xunit;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class ParetoWave3Tests
{
    [Fact]
    public void IcfResolver_AllowsComputeBufferDisposeReleaseAndRendererPropertyBlockAliases()
    {
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.ComputeBuffer", "Dispose", "Release", out var c1));
        Assert.Equal("Dispose", c1);
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.ComputeBuffer", "Release", "Dispose", out var c2));
        Assert.Equal("Dispose", c2);
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.Renderer", "GetPropertyBlock", "Internal_GetPropertyBlock", out var c3));
        Assert.Equal("GetPropertyBlock", c3);
        Assert.True(IcfResolver.TryCanonicalAlias("UnityEngine.Renderer", "SetPropertyBlock", "Internal_SetPropertyBlock", out var c4));
        Assert.Equal("SetPropertyBlock", c4);
        Assert.False(IcfResolver.TryCanonicalAlias("UnityEngine.ComputeBuffer", "Dispose", "GetData", out _));
    }

    [Fact]
    public void Win32GetFieldAddress_MatchesExactBodyAndRejectsOther()
    {
        // Exact Win32 il2cpp_codegen_get_field_address(obj, FieldInfo*) bytes
        byte[] bytes =
        [
            0x55,                         // push ebp
            0x8B, 0xEC,                   // mov ebp, esp
            0x8B, 0x55, 0x0C,             // mov edx, [ebp+0xC]
            0x56,                         // push esi
            0x8B, 0x72, 0x0C,             // mov esi, [edx+0xC]
            0x03, 0x75, 0x08,             // add esi, [ebp+8]
            0x8B, 0x4A, 0x08,             // mov ecx, [edx+8]
            0x8D, 0x46, 0xF8,             // lea eax, [esi-8]
            0x83, 0x79, 0x14, 0x00,       // cmp dword ptr [ecx+0x14], 0
            0x0F, 0x4D, 0xC6,             // cmovge eax, esi
            0x5E,                         // pop esi
            0x5D,                         // pop ebp
            0xC3,                         // ret
        ];
        var ins = Decode32(bytes, 0x1010AD10);
        Assert.True(RuntimeHelperMap.IsWin32GetFieldAddressInstructions(ins));

        byte[] negative = [0x55, 0x8B, 0xEC, 0x33, 0xC0, 0x5D, 0xC3];
        Assert.False(RuntimeHelperMap.IsWin32GetFieldAddressInstructions(Decode32(negative, 0x10100000)));
    }

    [Fact]
    public void Win32GetGenericVirtualMethod_MatchesExactBodyAndRejectsOther()
    {
        byte[] bytes =
        [
            0x55,                         // push ebp
            0x8B, 0xEC,                   // mov ebp, esp
            0x8B, 0x4D, 0x08,             // mov ecx, [ebp+8]
            0x33, 0xD2,                   // xor edx, edx
            0xF6, 0x41, 0x2F, 0x02,       // test byte ptr [ecx+0x2F], 2
            0x74, 0x08,                   // je +8
            0x8B, 0x41, 0x20,             // mov eax, [ecx+0x20]
            0x8B, 0x50, 0x04,             // mov edx, [eax+4]
            0x8B, 0x08,                   // mov ecx, [eax]
            0x8B, 0x45, 0x0C,             // mov eax, [ebp+0xC]
            0x8B, 0x40, 0x20,             // mov eax, [eax+0x20]
            0xFF, 0x70, 0x08,             // push dword ptr [eax+8]
            0x52,                         // push edx
            0x51,                         // push ecx
            0xE8, 0x1A, 0x01, 0x00, 0x00, // call rel32
            0x83, 0xC4, 0x0C,             // add esp, 0xC
            0x5D,                         // pop ebp
            0xC3,                         // ret
        ];
        Assert.True(RuntimeHelperMap.IsWin32GetGenericVirtualMethodInstructions(Decode32(bytes, 0x10159690)));

        byte[] negative = [0x55, 0x8B, 0xEC, 0x8B, 0x45, 0x08, 0x5D, 0xC3];
        Assert.False(RuntimeHelperMap.IsWin32GetGenericVirtualMethodInstructions(Decode32(negative, 0x10150000)));
    }

    [Fact]
    public void Win32StructCopy_MatchesMemcpyPrologueAndRepMovsb()
    {
        var a = new Assembler(32);
        a.push(edi);
        a.push(esi);
        a.mov(esi, __dword_ptr[esp + 0x10]);
        a.mov(ecx, __dword_ptr[esp + 0x14]);
        a.mov(edi, __dword_ptr[esp + 0x0C]);
        a.rep.movsb();
        a.mov(eax, __dword_ptr[esp + 0x0C]);
        a.pop(esi);
        a.pop(edi);
        a.ret();
        using var ms = new MemoryStream();
        a.Assemble(new StreamCodeWriter(ms), 0x10170FA0);
        Assert.True(RuntimeHelperMap.IsWin32StructCopyInstructions(Decode32(ms.ToArray(), 0x10170FA0)));

        byte[] negative = [0x57, 0x56, 0x5E, 0x5F, 0xC3];
        Assert.False(RuntimeHelperMap.IsWin32StructCopyInstructions(Decode32(negative, 0x10170000)));
    }

    [Fact]
    public void IsBoolSelectIndex_AcceptsXorWithZeroOrOne()
    {
        var module = new ModuleDefinition("Test", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var boolSig = module.CorLibTypeFactory.Boolean;
        var local = new AsmResolver.DotNet.Code.Cil.CilLocalVariable(boolSig);
        var arg = new LocalExpr(local);
        var inverted = new BinaryExpr(CilOpCodes.Xor, arg, new ConstExpr(1, ValueKind.I4), ValueKind.I4);
        var unchanged = new BinaryExpr(CilOpCodes.Xor, arg, new ConstExpr(0, ValueKind.I4), ValueKind.I4);
        var badMask = new BinaryExpr(CilOpCodes.Xor, arg, new ConstExpr(2, ValueKind.I4), ValueKind.I4);

        var method = typeof(MemoryResolver).GetMethod("IsBoolSelectIndex",
            BindingFlags.NonPublic | BindingFlags.Static)!;
        Assert.True((bool)method.Invoke(null, [inverted])!);
        Assert.True((bool)method.Invoke(null, [unchanged])!);
        Assert.False((bool)method.Invoke(null, [badMask])!);
    }

    [Fact]
    public void CallDispatcher_IsEmptyVoidRetBytes_MatchesOnlyRet0()
    {
        Assert.True(CallDispatcher.IsEmptyVoidRetBytes([0xC3]));
        Assert.True(CallDispatcher.IsEmptyVoidRetBytes([0xC2, 0x00, 0x00]));
        Assert.False(CallDispatcher.IsEmptyVoidRetBytes([0xC2, 0x04, 0x00]));
        Assert.False(CallDispatcher.IsEmptyVoidRetBytes([0x55]));
    }

    [Fact]
    public void CrtMathDiscovery_TryMatchWin32Sse2Pow_MatchesRealPrologueAndRejectsIncomplete()
    {
        // Real MSVC Win32 __libm_sse2_pow prologue bytes from 0x10176230 (including cmpw ax, 0x7F Immediate8to16).
        byte[] powBytes =
        [
            0x83, 0xEC, 0x10,                         // sub esp, 0x10
            0x0F, 0xAE, 0x5C, 0x24, 0x04,             // stmxcsr [esp+4]
            0x8B, 0x44, 0x24, 0x04,                   // mov eax, [esp+4]
            0x25, 0x80, 0x7F, 0x00, 0x00,             // and eax, 0x7F80
            0x3D, 0x80, 0x1F, 0x00, 0x00,             // cmp eax, 0x1F80
            0x0F, 0x85, 0x0F, 0x0B, 0x00, 0x00,       // jne +0xB0F
            0xD9, 0x3C, 0x24,                         // fnstcw [esp]
            0x66, 0x8B, 0x04, 0x24,                   // mov ax, [esp]
            0x66, 0x83, 0xE0, 0x7F,                   // and ax, 0x7F
            0x66, 0x83, 0xF8, 0x7F,                   // cmp ax, 0x7F (Immediate8to16)
            0x0F, 0x85, 0xFA, 0x0A, 0x00, 0x00,       // jne +0xAFA
            0x66, 0x0F, 0x13, 0x04, 0x24,             // movlpd [esp], xmm0
            0x66, 0x0F, 0x13, 0x4C, 0x24, 0x08,       // movlpd [esp+8], xmm1
            0x66, 0x0F, 0x73, 0xD0, 0x2C,             // psrlq xmm0, 0x2C
            0x66, 0x0F, 0xC5, 0xC0, 0x00,             // pextrw eax, xmm0, 0
        ];
        Assert.True(CrtMathDiscovery.TryMatchWin32Sse2Pow(Decode32(powBytes, 0x10176230)));

        // Truncate before movlpd [esp+8], xmm1 / psrlq / pextrw
        byte[] incomplete = powBytes[..54];
        Assert.False(CrtMathDiscovery.TryMatchWin32Sse2Pow(Decode32(incomplete, 0x10176230)));
    }

    [Fact]
    public void CrtMathDiscovery_TryMatchWin32RoundSingle_MatchesRoundfEvenAndRejectsMissingOddBit()
    {
        const ulong baseVa = 0x1000C690UL;
        const ulong modfVa = 0x10175A10UL;
        const ulong dtol3Va = 0x1016F3B0UL;
        var exports = new Dictionary<ulong, string>
        {
            [modfVa] = "modf",
            [dtol3Va] = "__dtol3",
        };

        var a = new Assembler(32);
        var done = a.CreateLabel();
        a.push(ebp);
        a.mov(ebp, esp);
        a.movss(xmm0, __dword_ptr[ebp + 8]);
        a.sub(esp, 0x10);
        a.cvtps2pd(xmm1, xmm0);
        a.lea(eax, __[ebp - 8]);
        a.push(eax);
        a.sub(esp, 8);
        a.movsd(__qword_ptr[esp], xmm1);
        a.call(modfVa);
        a.fstp(__qword_ptr[ebp - 0x10]);
        a.movsd(xmm0, __qword_ptr[ebp - 0x10]);
        a.add(esp, 0xC);
        a.ucomisd(xmm0, __qword_ptr[0x10EFEC50]);
        a.movsd(xmm0, __qword_ptr[ebp - 8]);
        a.call(dtol3Va);
        a.and(eax, 1);
        a.cvtpd2ps(xmm0, xmm0);
        a.je(done);
        a.addss(xmm0, __dword_ptr[0x10EF4530]);
        a.Label(ref done);
        a.movss(__dword_ptr[ebp + 8], xmm0);
        a.fld(__dword_ptr[ebp + 8]);
        a.mov(esp, ebp);
        a.pop(ebp);
        a.ret();
        using var ms = new MemoryStream();
        a.Assemble(new StreamCodeWriter(ms), baseVa);
        Assert.True(CrtMathDiscovery.TryMatchWin32RoundSingle(Decode32(ms.ToArray(), baseVa), _ => [], exports));

        // Remove `and eax, 1` -> must decline
        var neg = new Assembler(32);
        neg.push(ebp);
        neg.mov(ebp, esp);
        neg.movss(xmm0, __dword_ptr[ebp + 8]);
        neg.sub(esp, 0x10);
        neg.cvtps2pd(xmm1, xmm0);
        neg.lea(eax, __[ebp - 8]);
        neg.push(eax);
        neg.sub(esp, 8);
        neg.movsd(__qword_ptr[esp], xmm1);
        neg.call(modfVa);
        neg.fstp(__qword_ptr[ebp - 0x10]);
        neg.movsd(xmm0, __qword_ptr[ebp - 0x10]);
        neg.add(esp, 0xC);
        neg.ucomisd(xmm0, __qword_ptr[0x10EFEC50]);
        neg.movsd(xmm0, __qword_ptr[ebp - 8]);
        neg.call(dtol3Va);
        neg.cvtpd2ps(xmm0, xmm0);
        neg.addss(xmm0, __dword_ptr[0x10EF4530]);
        neg.movss(__dword_ptr[ebp + 8], xmm0);
        neg.fld(__dword_ptr[ebp + 8]);
        neg.mov(esp, ebp);
        neg.pop(ebp);
        neg.ret();
        using var msNeg = new MemoryStream();
        neg.Assemble(new StreamCodeWriter(msNeg), baseVa);
        Assert.False(CrtMathDiscovery.TryMatchWin32RoundSingle(Decode32(msNeg.ToArray(), baseVa), _ => [], exports));
    }

    [Theory]
    [InlineData(0x55, 1)]
    [InlineData(0xAA, 2)]
    [InlineData(0xFF, 3)]
    public void ScalarIdioms_ShufpsSelfBroadcastAllLanes_EmitsPackedFloat4(byte imm, int expectedLane)
    {
        var mod = new ModuleDefinition("ShufpsBroadcast", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = mod.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, corlib);
        var writer = new OperandWriter(regs, slots, null!);
        var idioms = new ScalarIdioms(regs, reader, writer, corlib, null!, null!);
        var ctx = new EmitContext(body.Instructions, mod, StubAssemblyBuilder.CreateIntrinsics(mod));

        var lanes = new Expr[4];
        for (var i = 0; i < 4; i++)
            lanes[i] = new LocalExpr(regs.NewLocal(corlib.Single));
        regs.Set(Register.XMM1, new PackedFloat4Expr(lanes[0], lanes[1], lanes[2], lanes[3], corlib.Single));

        var a = new Assembler(64);
        a.shufps(xmm1, xmm1, imm);
        using var ms = new MemoryStream();
        a.Assemble(new StreamCodeWriter(ms), 0x180001000UL);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(ms.ToArray()), 0x180001000UL);
        decoder.Decode(out var ins);

        Assert.True(idioms.TryTranslate(ctx, ins));
        var result = Assert.IsType<PackedFloat4Expr>(regs.Get(Register.XMM1));
        Assert.Same(lanes[expectedLane], result.Lane0);
        Assert.Same(lanes[expectedLane], result.Lane1);
        Assert.Same(lanes[expectedLane], result.Lane2);
        Assert.Same(lanes[expectedLane], result.Lane3);
    }

    [Fact]
    public void Win32ArrayHelpers_DetectThiscallAddressAndFoldedMovupsCopy()
    {
        const ulong baseVa = 0x10000000UL;
        const ulong addrVa = 0x1000FF50UL;
        const ulong copyVa = 0x100024D0UL;
        const ulong negVa = 0x10001000UL;

        // Exact ArrayElementAddress ret 4 (0x1000FF50)
        var aAddr = new Assembler(32);
        var throwAddr = aAddr.CreateLabel();
        aAddr.push(ebp);
        aAddr.mov(ebp, esp);
        aAddr.mov(edx, __dword_ptr[ebp + 8]);
        aAddr.cmp(__dword_ptr[ecx + 0xC], edx);
        aAddr.jae(throwAddr);
        aAddr.mov(eax, __dword_ptr[ecx]);
        aAddr.mov(eax, __dword_ptr[eax + 0x8C]);
        aAddr.imul(eax, edx);
        aAddr.add(eax, 0x10);
        aAddr.add(eax, ecx);
        aAddr.pop(ebp);
        aAddr.ret(4);
        aAddr.Label(ref throwAddr);
        aAddr.call(0x1010A130);
        using var msAddr = new MemoryStream();
        aAddr.Assemble(new StreamCodeWriter(msAddr), addrVa);
        var dAddr = MakeDisasm32(baseVa, addrVa, msAddr.ToArray());
        Assert.True(RuntimeHelperMap.IsArrayElementAddress(dAddr, addrVa, 0x0C, out var addrPop));
        Assert.Equal(4, addrPop);

        // Exact ArrayElementCopy ret 0x14 with compiler-folded (idx+1)*2*8 == 16 + idx*16 (0x100024D0)
        var aCopy = new Assembler(32);
        var throwCopy = aCopy.CreateLabel();
        aCopy.push(ebp);
        aCopy.mov(ebp, esp);
        aCopy.mov(eax, __dword_ptr[ebp + 8]);
        aCopy.cmp(__dword_ptr[ecx + 0xC], eax);
        aCopy.jae(throwCopy);
        aCopy.movups(xmm0, __xmmword_ptr[ebp + 0xC]);
        aCopy.inc(eax);
        aCopy.add(eax, eax);
        aCopy.movups(__xmmword_ptr[ecx + eax * 8], xmm0);
        aCopy.pop(ebp);
        aCopy.ret(0x14);
        aCopy.Label(ref throwCopy);
        aCopy.call(0x1010A130);
        using var msCopy = new MemoryStream();
        aCopy.Assemble(new StreamCodeWriter(msCopy), copyVa);
        var dCopy = MakeDisasm32(baseVa, copyVa, msCopy.ToArray());
        Assert.True(RuntimeHelperMap.IsArrayElementCopy(dCopy, copyVa, 0x0C, 0x10, out var copyPop));
        Assert.Equal(0x14, copyPop);

        // Negative: plain ret 0 without bounds check
        byte[] negBytes = [0x55, 0x8B, 0xEC, 0x33, 0xC0, 0x5D, 0xC3];
        var dNeg = MakeDisasm32(baseVa, negVa, negBytes);
        Assert.False(RuntimeHelperMap.IsArrayElementAddress(dNeg, negVa, 0x0C, out _));
        Assert.False(RuntimeHelperMap.IsArrayElementCopy(dNeg, negVa, 0x0C, 0x10, out _));
    }

    [Fact]
    public void Win32RgctxClassInit_MatchesExactSubE840AndRejectsOther()
    {
        byte[] bytes =
        [
            0x55,                               // push ebp
            0x8B, 0xEC,                         // mov ebp, esp
            0x8B, 0x4D, 0x0C,                   // mov ecx, [ebp+0xC]
            0x8B, 0x45, 0x08,                   // mov eax, [ebp+0x8]
            0x8B, 0x04, 0x88,                   // mov eax, [eax+ecx*4]
            0xF6, 0x80, 0xBD, 0x00, 0x00, 0x00, 0x01, // test byte ptr [eax+0xBD], 1
            0x75, 0x09,                         // jne +9
            0x50,                               // push eax
            0xE8, 0x15, 0x93, 0x0F, 0x00,       // call ClassInit
            0x83, 0xC4, 0x04,                   // add esp, 4
            0x5D,                               // pop ebp
            0xC3,                               // ret
        ];
        Assert.True(RuntimeHelperMap.IsWin32RgctxClassInitInstructions(Decode32(bytes, 0x1000E840)));

        byte[] negative = [0x55, 0x8B, 0xEC, 0x8B, 0x45, 0x08, 0x5D, 0xC3];
        Assert.False(RuntimeHelperMap.IsWin32RgctxClassInitInstructions(Decode32(negative, 0x1000E800)));
    }

    private static X64Disassembler MakeDisasm32(ulong imageBase, ulong secVa, byte[] bytes)
    {
        var img = new SyntheticImage32(imageBase, secVa, bytes);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var map = (MethodAddressMap)RuntimeHelpers.GetUninitializedObject(typeof(MethodAddressMap));
        typeof(MethodAddressMap).GetField("_imageBase", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(map, imageBase);
        var funcsField = typeof(MethodAddressMap).GetField("_functions", BindingFlags.NonPublic | BindingFlags.Instance)!;
        funcsField.SetValue(map, Array.CreateInstance(funcsField.FieldType.GetElementType()!, 0));
        typeof(MethodAddressMap).GetField("_sortedStarts", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(map, Array.Empty<ulong>());
        var sym = new NativeSymbolizer(null!, null!, reg, null!, map);
        return new X64Disassembler(sym);
    }

    private sealed class SyntheticImage32(ulong imageBase, ulong secVa, byte[] bytes) : IBinaryImage
    {
        public string Path => "synthetic32.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X86;
        public bool Is64Bit => false;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections { get; } =
            [new BinarySection(".text", secVa - imageBase, (ulong)bytes.Length, 0, bytes.Length,
                IsExecutable: true, IsWritable: false, IsReadable: true)];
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

    private static List<Instruction> Decode32(byte[] code, ulong ip)
    {
        var decoder = Decoder.Create(32, new ByteArrayCodeReader(code), ip);
        var list = new List<Instruction>();
        while (decoder.IP < ip + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return list;
    }
}
