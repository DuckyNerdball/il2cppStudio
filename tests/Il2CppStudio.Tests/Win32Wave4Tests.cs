using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Win32Wave4Tests
{
    private const ulong BaseVa = 0x10001000;
    private const uint GlobalClassVa = 0x112AD52C;
    private const ulong ClassInitHelperVa = 0x1010A1F0;
    private const ulong DestroyVa = 0x10200000;

    public struct ImplicitMaskSample
    {
        public int Mask;
        public static implicit operator int(ImplicitMaskSample m) => m.Mask;
        public static implicit operator ImplicitMaskSample(int v) => new() { Mask = v };
    }

    public struct SameLayoutNoImplicitSample
    {
        public int Mask;
    }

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
        Dictionary<ulong, MetadataUsage>? usages = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            if (usages is not null)
            {
                var writable = (Dictionary<ulong, MetadataUsage>)reg.MetadataUsages;
                foreach (var (k, v) in usages)
                    writable[k] = v;
            }
            return new BlockGraph(ins, reg, helperKind: helperKind, returnReg: Register.RAX);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    private static string Render(SyntaxTree tree)
    {
        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    [Fact]
    public void RepairErasedAssignments_PreservesUserDefinedImplicitConversion_WithoutReinterpret()
    {
        using var pe = new PEFile(typeof(Win32Wave4Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var intType = compilation.FindType(typeof(int));
        var implicitMask = compilation.FindType(typeof(ImplicitMaskSample));
        var plainMask = compilation.FindType(typeof(SameLayoutNoImplicitSample));

        var toMaskType = new SimpleType("ImplicitMaskSample");
        toMaskType.AddAnnotation(new TypeResolveResult(implicitMask));
        var fromInt = new IdentifierExpression("raw");
        fromInt.AddAnnotation(new ResolveResult(intType));

        var toIntType = new PrimitiveType("int");
        toIntType.AddAnnotation(new TypeResolveResult(intType));
        var fromMask = new IdentifierExpression("mask");
        fromMask.AddAnnotation(new ResolveResult(implicitMask));

        var toPlainType = new SimpleType("SameLayoutNoImplicitSample");
        toPlainType.AddAnnotation(new TypeResolveResult(plainMask));
        var fromIntPlain = new IdentifierExpression("raw2");
        fromIntPlain.AddAnnotation(new ResolveResult(intType));

        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(toMaskType, "a", fromInt),
                new VariableDeclarationStatement(toIntType, "b", fromMask),
                new VariableDeclarationStatement(toPlainType, "c", fromIntPlain),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.RepairErasedAssignments(tree);
        var output = Render(tree);

        Assert.Contains("ImplicitMaskSample a = raw;", output);
        Assert.Contains("int b = mask;", output);
        // Negative control: struct with identical layout but NO op_Implicit still gets Reinterpret.
        Assert.Contains("Reinterpret<", output);
        Assert.Contains("SameLayoutNoImplicitSample", output);
    }

    [Fact]
    public void Win32ArrayCursorRecovery_MatchesPreheaderWithMultiplePredecessors()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave4Cursor", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            var ins = Assemble32(a =>
            {
                var preheader = a.CreateLabel();
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                // Two predecessors into preheader (if/else before loop)
                a.test(edx, edx);
                a.jne(preheader);
                a.nop();
                a.Label(ref preheader);
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.Label(ref header);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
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
            var graph = new BlockGraph(ins, reg, returnReg: Register.RAX);
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var recovery = new Win32ArrayCursorRecovery(graph, regs, mem);

            var leaIns = ins.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.True(recovery.TryIntercept(ctx, leaIns));
            var readIns = ins.First(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.MemoryBase == Register.EAX && i.MemoryDisplacement32 == 0);
            Assert.True(recovery.TryRead(readIns, out var elem));
            Assert.IsType<ArrayElementExpr>(elem);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InstructionTranslator_OrMinusOneAndAndZero_ProducesConstantWithoutReadingDeadRegister()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave4BitOps", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var sym = new NativeSymbolizer(null!, null!, reg, null!, null!);
            var ops = new OperandReader(regs, slots, mem, sym, corlib);
            var writer = new OperandWriter(regs, slots, mem);
            var arith = new InstructionTranslators(regs, ops, writer, corlib, new ScalarIdioms(regs, ops, writer, corlib, reg.Reader, mem));
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

            var ins = Assemble32(a =>
            {
                a.or(eax, -1);
                a.and(ecx, 0);
                a.ret();
            });

            regs.Set(Register.EAX, new NativeExpr("Application_TypeInfo", ValueKind.I4));
            regs.Set(Register.ECX, new NativeExpr("dead_value", ValueKind.I4));

            Assert.True(arith.Translate(ctx, ins[0]));
            Assert.True(arith.Translate(ctx, ins[1]));

            var eaxVal = Assert.IsType<ConstExpr>(regs.Get(Register.EAX));
            Assert.Equal(-1, eaxVal.Value);
            var ecxVal = Assert.IsType<ConstExpr>(regs.Get(Register.ECX));
            Assert.Equal(0, ecxVal.Value);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_Win32ClassInitGuard_ElidesRegisterZeroCmpAndSpacedReload()
    {
        var ins = Assemble32(a =>
        {
            var skip = a.CreateLabel();
            a.cmp(__dword_ptr[ecx + 0x74], ebx);
            a.jne(skip);
            a.push(ecx);
            a.call(ClassInitHelperVa);
            a.mov(ecx, __dword_ptr[GlobalClassVa]);
            a.add(esp, 4);
            a.Label(ref skip);
            a.mov(eax, __dword_ptr[ecx + 0x5C]);
            a.ret();
        });

        var usages = new Dictionary<ulong, MetadataUsage>
        {
            [GlobalClassVa] = new MetadataUsage(GlobalClassVa, MetadataUsageKind.TypeInfo, 1),
        };
        var graph = MakeWin32Graph(ins,
            helperKind: va => va == ClassInitHelperVa ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown,
            usages: usages);

        for (var k = 0; k <= 5; k++)
            Assert.Contains(k, graph.Elided);
        Assert.DoesNotContain(6, graph.Elided);
    }

    [Fact]
    public void RegisterTracker_IncomingStructSpan_InvalidatesOnlyOverwrittenKeys()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave4Slots", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var method = new MethodDefinition("Setter",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(corlib.Void, [corlib.Int32]));
            var arg = new ArgExpr(method.Parameters[0], corlib.Int32);

            regs.RegisterIncomingStruct(8, arg, 24);
            Assert.True(regs.TryFindIncomingStruct(8, 16, out var found0, out var off0));
            Assert.Same(arg, found0);
            Assert.Equal(0, off0);
            Assert.True(regs.TryFindIncomingStruct(24, 8, out var found16, out var off16));
            Assert.Same(arg, found16);
            Assert.Equal(16, off16);

            // Writing to slot 24 invalidates reads overlapping 24..27, while slot 8 remains valid.
            regs.SetSlot(24, new ConstExpr(42, ValueKind.I4), 4);
            Assert.False(regs.TryFindIncomingStruct(24, 4, out _, out _));
            Assert.True(regs.TryFindIncomingStruct(8, 16, out _, out _));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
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
