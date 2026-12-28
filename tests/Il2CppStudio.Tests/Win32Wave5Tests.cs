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
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Win32Wave5Tests
{
    private const ulong BaseVa = 0x10001000;
    private const ulong DestroyVa = 0x10200000;

    public struct ImplicitMaskSample
    {
        public int m_Mask;
        public static implicit operator int(ImplicitMaskSample m) => m.m_Mask;
        public static implicit operator ImplicitMaskSample(int v) => new() { m_Mask = v };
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

    private static BlockGraph MakeWin32Graph(IReadOnlyList<Instruction> ins)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, returnReg: Register.RAX);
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
    public void BlockGraph_IsLoopHeader_DistinguishesTrueLoopFromTailMergedBranch()
    {
        var tailMerged = Assemble32(a =>
        {
            var sharedCall = a.CreateLabel();
            var alt = a.CreateLabel();
            var done = a.CreateLabel();
            a.test(eax, eax);
            a.jne(alt);
            a.Label(ref sharedCall);
            a.call(DestroyVa);
            a.Label(ref done);
            a.ret();
            a.Label(ref alt);
            a.mov(eax, 1);
            a.jmp(sharedCall); // higher-address block jumping backward to a non-cyclic tail!
        });
        var tmGraph = MakeWin32Graph(tailMerged);
        var callVa = tailMerged.First(i => i.Mnemonic == Mnemonic.Call).IP;
        var callBlock = tmGraph.BlockAt(callVa);
        Assert.NotNull(callBlock);
        Assert.False(tmGraph.IsLoopHeader(callBlock!));

        var trueLoop = Assemble32(a =>
        {
            var header = a.CreateLabel();
            var exit = a.CreateLabel();
            a.Label(ref header);
            a.dec(ecx);
            a.je(exit);
            a.jmp(header);
            a.Label(ref exit);
            a.ret();
        });
        var loopGraph = MakeWin32Graph(trueLoop);
        var loopBlock = loopGraph.BlockAt(BaseVa);
        Assert.NotNull(loopBlock);
        Assert.True(loopGraph.IsLoopHeader(loopBlock!));
    }

    [Fact]
    public void OperandWriter_WholeStructSelfCopyIntoBoundSlot_PreservesStructSlotBinding()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5Slot", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var writer = new OperandWriter(regs, slots, mem);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

            var boundLocal = slots.GetOrCreate(16, corlib.Int32, 4, isMutableLvalue: false);
            var rectType = new TypeDefinition("UnityEngine", "Rect", TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed,
                new TypeReference(module, corlib.CorLibScope, "System", "ValueType"));
            var xField = new FieldDefinition("x", FieldAttributes.Public, corlib.Single);
            rectType.Fields.Add(xField);
            module.TopLevelTypes.Add(rectType);
            // Note: without metadata registration, ValueSize(struct) defaults to pointer size (4).
            var rectSig = rectType.ToTypeSignature(isValueType: true);
            var rectLocal = slots.GetOrCreate(32, rectSig, 4, isMutableLvalue: false);
            var ins = Assemble32(a =>
            {
                a.mov(__dword_ptr[ebp + 32], eax);
                a.ret();
            })[0];

            regs.RspDelta = 0;
            // Self-copy at offset 0 of size == ValueSize(rectSig) must keep `rectLocal` bound in StructSlotTable.
            writer.Write(ctx, ins, new LocalExpr(rectLocal));
            Assert.True(slots.TryFind(32, out var stillBound, out var off));
            Assert.Same(rectLocal, stillBound);
            Assert.Equal(0, off);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void CallEmitter_Win32ThisCandidate_DoesNotSkipStructThisWhenNextSlotIsZeroMethodInfo()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5This", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);

            // Case 1: Touch::get_phase(&touch, 0) -> s0 is bound &touch, s1 is 0 (MethodInfo*). Must keep s0!
            slots.GetOrCreate(64, corlib.Int32, 4, isMutableLvalue: true);
            var s0Touch = new StackAddrPlaceholder(64);
            regs.SetSlot(0, s0Touch, 4);
            regs.SetSlot(4, new ConstExpr(0, ValueKind.I4), 4);
            Assert.Same(s0Touch, emitter.Win32ThisCandidate());

            // Case 2: Vector3::get_normalized(&retBuf, &vec) -> s0 is unbound &retBuf, s1 is &vec. Must pick s1!
            var s0RetBuf = new StackAddrPlaceholder(128);
            var s1Vec = new StackAddrPlaceholder(160);
            regs.SetSlot(0, s0RetBuf, 4);
            regs.SetSlot(4, s1Vec, 4);
            Assert.Same(s1Vec, emitter.Win32ThisCandidate());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ArrayCursorRecovery_MatchesPreheaderSpillWithLatchUpdateStore()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5Cursor", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            // Mirrors HandObjectFalls: spill in preheader right after lea, reload + update-store in latch.
            var ins = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax); // preheader spill
                a.Label(ref header);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax); // latch update store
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
    public void RetargetDisjointFieldReceivers_UsesCastInsteadOfReinterpretForImplicitConversion()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var intType = compilation.FindType(typeof(int));
        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var maskField = maskType.GetFields(f => f.Name == "m_Mask").Single();

        var literal = new PrimitiveExpression(8192);
        literal.AddAnnotation(new ResolveResult(intType));
        var memberRef = new MemberReferenceExpression(literal, "m_Mask");
        memberRef.AddAnnotation(new MemberResolveResult(null, maskField));

        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), memberRef)),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.RetargetDisjointFieldReceivers(tree);
        var output = Render(tree);

        Assert.DoesNotContain("Reinterpret<", output);
        Assert.Contains("ImplicitMaskSample", output);
        Assert.Contains(".m_Mask", output);
    }

    [Fact]
    public void DropIdentityCastMemberReceivers_UnwrapsStructIdentityCastOnLhs()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var astType = new SimpleType("ImplicitMaskSample");
        astType.AddAnnotation(new TypeResolveResult(maskType));
        var localId = new IdentifierExpression("s");
        localId.AddAnnotation(new ResolveResult(maskType));
        var cast = new CastExpression(astType, localId);
        var member = new MemberReferenceExpression(new ParenthesizedExpression(cast), "m_Mask");
        var assign = new AssignmentExpression(member, new PrimitiveExpression(1));

        var varType = new SimpleType("ImplicitMaskSample");
        varType.AddAnnotation(new TypeResolveResult(maskType));
        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(varType, "s"),
                new ExpressionStatement(assign),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.Apply(tree);
        var output = Render(tree);
        Assert.Contains("s.m_Mask = 1;", output);
        Assert.DoesNotContain("(ImplicitMaskSample)s", output);
    }

    [Fact]
    public void MemoryResolver_RebasesAddMarkerConstLoadToVTableEntry()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5VtRebase", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            var sink = new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
            var model = Il2CppStudio.Core.Metadata.MetadataModel.Build(md, sink);
            var names = new Il2CppStudio.Core.Analysis.TypeNameService(md, model, null);
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, model, reg, names, null!, module, new(), pointerSize: 4);

            var klass = new MarkerExpr(MarkerKind.Klass, 1, "Foo->klass", new ConstExpr(0, ValueKind.Ref));
            var added = new BinaryExpr(CilOpCodes.Add, klass, new ConstExpr(mem.VTableOffset, ValueKind.I4), ValueKind.I4);
            var loaded = mem.Load(added, null, 1, 0, 4);
            var vt = Assert.IsType<MarkerExpr>(loaded);
            Assert.Equal(MarkerKind.VTableEntry, vt.Marker);
            Assert.Equal(0, vt.Index);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InlinedTypeTestRecovery_MatchesWin32SevenInstructionKlassReloadCore()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var ins = Assemble32(a =>
            {
                var fail = a.CreateLabel();
                a.mov(eax, __dword_ptr[edx]);
                a.mov(ecx, __dword_ptr[0x112A0000]);
                a.mov(al, __byte_ptr[eax + 0xB8]); // clobbers eax!
                a.cmp(al, __byte_ptr[ecx + 0xB8]);
                a.jb(fail);
                a.mov(eax, __dword_ptr[edx]); // reload klass ptr!
                a.movzx(ebx, __byte_ptr[ecx + 0xB8]);
                a.mov(eax, __dword_ptr[eax + 0x64]);
                a.cmp(__dword_ptr[eax + ebx * 4 - 4], ecx);
                a.jne(fail);
                a.mov(eax, 1);
                a.ret();
                a.Label(ref fail);
                a.xor(eax, eax);
                a.ret();
            });
            var graph = MakeWin32Graph(ins);
            var usage = new MetadataUsage(0x112A0000, MetadataUsageKind.TypeInfo, 1);
            var count = InlinedTypeTestRecovery.Recover(graph,
                addr => addr == 0x112A0000 ? usage : null,
                typeHierarchyOffset: 0x64,
                typeHierarchyDepthOffset: 0xB8,
                isTrapVa: _ => false);
            Assert.Equal(1, count);
            Assert.Single(graph.TypeTestBranches);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ArrayCursorRecovery_WalksBackAcrossTrapOnlyNullCheckForIndexZero()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5CursorTrap", KnownCorLibs.SystemRuntime_v8_0_0_0);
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
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                var trap = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.test(ecx, ecx);
                a.je(trap); // splits preheader away from xor!
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.Label(ref header);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
                a.Label(ref trap);
                a.call(DestroyVa);
                a.int3();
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
    public void CastFixups_PreservesUserDefinedImplicitCastFromIntToStruct()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var intType = compilation.FindType(typeof(int));
        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var astType = new SimpleType("ImplicitMaskSample");
        astType.AddAnnotation(new TypeResolveResult(maskType));
        var lit = new PrimitiveExpression(8192);
        lit.AddAnnotation(new ResolveResult(intType));
        var cast = new CastExpression(astType, lit);
        var member = new MemberReferenceExpression(new ParenthesizedExpression(cast), "m_Mask");

        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), member)),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.Apply(tree);
        var output = Render(tree);
        Assert.DoesNotContain("Reinterpret<", output);
        Assert.Contains("(ImplicitMaskSample)8192", output);
    }

    [Fact]
    public void Win32ArrayCursorRecovery_SkipsMultibyteNopUsingActiveCursorRegister()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave6CursorNop", KnownCorLibs.SystemRuntime_v8_0_0_0);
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
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.Label(ref header);
                a.nop(__dword_ptr[eax]); // MSVC 0F 1F 00 alignment nop!
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax);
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
    public void IcfResolver_TryImplicitlyConvertibleAlias_MatchesMaterialColorVectorPairs()
    {
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetColor", "SetVector", out var setCanon));
        Assert.Equal("SetColor", setCanon);
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetVector", "SetColor", out var setCanonRev));
        Assert.Equal("SetColor", setCanonRev);
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "GetColor", "GetVector", out var getCanon));
        Assert.Equal("GetColor", getCanon);
        Assert.False(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetFloat", "SetInt", out _));
        Assert.False(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Shader", "SetColor", "SetVector", out _));
    }

    [Fact]
    public void CallEmitter_ReceiverType_ResolvesStackAddrPlaceholderFromSlotExpr()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave6RecvType", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);

            var method = new MethodDefinition("Validate", MethodAttributes.Public,
                MethodSignature.CreateInstance(corlib.Char, [corlib.Char]));
            regs.SetSlot(16, new ArgExpr(method.Parameters[0], corlib.Char), 2);
            regs.RspDelta = 24;
            regs.SetSlot(regs.SlotKey(0), new StackAddrPlaceholder(16), 4);
            regs.SetSlot(regs.SlotKey(4), new ConstExpr(0, ValueKind.I4), 4);

            Assert.Equal(corlib.Char, emitter.ReceiverType());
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
