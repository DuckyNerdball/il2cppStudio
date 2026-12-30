using System.Buffers.Binary;
using System.Reflection;
using System.Text;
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
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Serilog;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic Win32 x86 lifting and AST regression guards covering the
/// highest-risk patterns across Granny 3 and the win/32 templates.
/// </summary>
public sealed class Win32RegressionGuardTests
{
    private const ulong BaseVa = 0x10001000;
    private const uint GlobalClassVa = 0x112AD52C;
    private const uint TargetTypeVa = 0x112AD540;
    private const ulong ClassInitHelperVa = 0x1010A1F0;

    public delegate void GuardAction<in T>(T arg);
    public delegate void GuardAction<in T1, in T2>(T1 arg1, T2 arg2);

    public class GuardEventBase<T>
    {
        public void RemoveListener(GuardAction<T> callback) => _ = callback;
    }

    public class GuardEventBase<T0, T1>
    {
        public void RemoveListener(GuardAction<T0, T1> callback) => _ = callback;
    }

    public sealed class GuardCharIntEvent : GuardEventBase<char, int>
    {
    }

    public sealed class GuardConcreteHolder
    {
        public GuardCharIntEvent onCharacterSelection => new();
    }

    public sealed class GuardErasedHolder
    {
        public GuardEventBase<object> onCharacterSelection => new();
    }

    public struct ColorLikeSrc
    {
        public float R;
        public static implicit operator ColorLikeDst(ColorLikeSrc s) => new() { R = s.R };
    }

    public struct ColorLikeDst
    {
        public float R;
        public static explicit operator ColorLikeSrc(ColorLikeDst d) => new() { R = d.R };
    }

    public struct PlainStructA
    {
        public float R;
    }

    public struct PlainStructB
    {
        public float R;
    }

    private static IReadOnlyList<Instruction> Assemble32(Action<Assembler> build)
    {
        var asm = new Assembler(32);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var bytes = stream.ToArray();
        var decoder = Iced.Intel.Decoder.Create(32, bytes, BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static string Render(SyntaxTree tree)
    {
        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var s in statements) body.Add(s);
        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = body,
        };
        return new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };
    }

    private static DecompilerTypeSystem LoadSelfCompilation(out PEFile pe)
    {
        pe = new PEFile(typeof(Win32RegressionGuardTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        return new DecompilerTypeSystem(pe, resolver);
    }

    private static (GlobalMetadata Md, TestImage32 Image, Il2CppRegistration Reg, MemoryResolver Mem,
        StubAssemblyBuilder Stubs, ModuleDefinition Module, TypeSignature QuaternionSig, DiagnosticCollector Sink)
        BuildMinimalQuaternionMetadata32(string[] fieldNames)
    {
        var strMs = new MemoryStream();
        int AddStr(string s)
        {
            var off = (int)strMs.Position;
            strMs.Write(Encoding.UTF8.GetBytes(s));
            strMs.WriteByte(0);
            return off;
        }
        AddStr("");
        var qNameIdx = AddStr("Quaternion");
        var qNsIdx = AddStr("UnityEngine");
        var fNameIdxs = fieldNames.Select(AddStr).ToArray();
        var imgNameIdx = AddStr("Test.dll");
        var asmNameIdx = AddStr("Test");

        var asmBytes = new byte[64];
        BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(0, 4), 0);
        BinaryPrimitives.WriteUInt32LittleEndian(asmBytes.AsSpan(4, 4), 0x20000001u);
        BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(16, 4), asmNameIdx);

        var imgBytes = new byte[40];
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(0, 4), imgNameIdx);
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(4, 4), 0);
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(8, 4), 0);
        BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(12, 4), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(24, 4), 0x00000001u);

        var strBytes = strMs.ToArray();

        var fieldBytes = new byte[4 * 12];
        for (var i = 0; i < 4; i++)
        {
            BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12, 4), fNameIdxs[i]);
            BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 4, 4), 0);
            BinaryPrimitives.WriteUInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 8, 4), (uint)(0x04000001 + i));
        }

        // v31 Il2CppTypeDefinition is 88 bytes.
        var tdBytes = new byte[88];
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(0, 4), qNameIdx);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(4, 4), qNsIdx);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(8, 4), 1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(12, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(16, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(20, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(24, 4), -1);
        BinaryPrimitives.WriteUInt32LittleEndian(tdBytes.AsSpan(28, 4), 0x00100101u);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(32, 4), 0);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(36, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(40, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(44, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(48, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(52, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(56, 4), -1);
        BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(60, 4), -1);
        BinaryPrimitives.WriteUInt16LittleEndian(tdBytes.AsSpan(68, 2), 4);
        BinaryPrimitives.WriteUInt32LittleEndian(tdBytes.AsSpan(80, 4), 1u);

        var hdr = new byte[256];
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.AsSpan(0, 4), 0xFAB11BAFu);
        BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(4, 4), 31);
        var pos = hdr.Length;
        void SetSec(int hdrOff, byte[] data)
        {
            BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff, 4), pos);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff + 4, 4), data.Length);
            pos += data.Length;
        }
        SetSec(24, strBytes);
        SetSec(96, fieldBytes);
        SetSec(160, tdBytes);
        SetSec(168, imgBytes);
        SetSec(176, asmBytes);
        var mdBytes = new byte[pos];
        hdr.CopyTo(mdBytes, 0);
        var w = hdr.Length;
        strBytes.CopyTo(mdBytes, w); w += strBytes.Length;
        fieldBytes.CopyTo(mdBytes, w); w += fieldBytes.Length;
        tdBytes.CopyTo(mdBytes, w); w += tdBytes.Length;
        imgBytes.CopyTo(mdBytes, w); w += imgBytes.Length;
        asmBytes.CopyTo(mdBytes, w);

        var imgMem = new byte[0x40];
        BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x04, 4), 0x0Cu << 16); // R4
        BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x0C, 4), 0x11u << 16); // ValueType
        for (var i = 0; i < 4; i++)
            BinaryPrimitives.WriteInt32LittleEndian(imgMem.AsSpan(0x10 + i * 4, 4), 8 + i * 4);
        BinaryPrimitives.WriteInt32LittleEndian(imgMem.AsSpan(0x20, 4), 24);

        var sink = new DiagnosticCollector(new LoggerConfiguration().CreateLogger());
        var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
        var model = MetadataModel.Build(md, sink);
        var image = new TestImage32(imgMem);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        typeof(Il2CppRegistration).GetField("_md", BindingFlags.Instance | BindingFlags.NonPublic)!
            .SetValue(reg, md);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[0x10001000UL, 0x10001008UL]);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.FieldOffsetTableVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[0x10001010UL]);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeSizeTableVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[0x10001020UL]);
        var names = new TypeNameService(md, model, reg);
        var stubs = new StubAssemblyBuilder(md, model, reg, names, sink);
        var stubMod = stubs.GetModule(0);
        var module = stubMod.Module;
        var qSig = stubs.GetTypeDef(0)!.ToTypeSignature(isValueType: true);
        var mem = new MemoryResolver(md, model, reg, names, stubs, module, MemoryResolver.BuildTypeIndex(model), pointerSize: 4);
        return (md, image, reg, mem, stubs, module, qSig, sink);
    }

    [Fact]
    public void DeferredSlotPhi_AndSaveSlots_RejectWrappedNativeExpr_OnWin32()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var module = new ModuleDefinition("Win32GuardDeferredPhi", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { AllowDeferredJoins = true };
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

            var entry = new NativeBlock { Start = 0, End = 1, Va = BaseVa };
            var other = new NativeBlock { Start = 1, End = 2, Va = BaseVa + 0x10 };
            var join = new NativeBlock { Start = 2, End = 3, Va = BaseVa + 0x20 };
            entry.Successors.Add(join);
            other.Successors.Add(join);
            join.Predecessors.Add(entry);
            join.Predecessors.Add(other);

            // entry: wrapped NativeExpr("rbp") and BinaryExpr(..., NativeExpr("rbx")) must be rejected.
            regs.EnterBlock(entry, isEntry: true);
            regs.SetSlot(24, new ConvExpr(new NativeExpr("rbp", ValueKind.I8) { Producer = "unknown-register" }, corlib.Int32), width: 4);
            regs.SetSlot(28, new BinaryExpr(CilOpCodes.Add, new NativeExpr("rbx", ValueKind.I8) { Producer = "unknown-register" }, new ConstExpr(4, ValueKind.I8), ValueKind.I8), width: 4);
            regs.SetSlot(32, new ConstExpr(1, ValueKind.I4), width: 4);

            regs.EmitEntrySlotPhiStores(ctx, join);
            var scalarPhi = Assert.IsType<LocalExpr>(regs.GetSlot(32));
            regs.SpillLiveOut(ctx, entry);

            // join (with `other` still unlifted): triggers RestoreSlots + TryDeferredSlotPhi.
            regs.EnterBlock(join, isEntry: false);
            Assert.IsType<LocalExpr>(regs.GetSlot(32));

            // other: SaveSlots runs against join's _entrySlotLocals.
            regs.EnterBlock(other, isEntry: false);
            regs.SetSlot(24, new ConvExpr(new NativeExpr("rbp", ValueKind.I8) { Producer = "unknown-register" }, corlib.Int32), width: 4);
            regs.SetSlot(28, new ConvExpr(new NativeExpr("rbx", ValueKind.I8) { Producer = "unknown-register" }, corlib.Int32), width: 4);
            regs.SetSlot(32, new ConstExpr(2, ValueKind.I4), width: 4);
            regs.SpillLiveOut(ctx, other);

            Assert.DoesNotContain(body.Instructions, ins => ins.OpCode == CilOpCodes.Ldstr && ins.Operand is "rbp" or "rbx");
            Assert.DoesNotContain(body.Instructions, ins => ins.OpCode == CilOpCodes.Call && ins.Operand?.ToString()?.Contains("Asm", StringComparison.Ordinal) == true);
            Assert.Equal(2, body.Instructions.Count(ins => ins.OpCode == CilOpCodes.Stloc && ReferenceEquals(ins.Operand, scalarPhi.Local)));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32FourFloatStackSpill_MovupsRead_IntoStructPhiLocal_StoresAllFourComponents()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var fNames = new[] { "x", "y", "z", "w" };
            var (md, image, _, mem, stubs, module, qSig, _) = BuildMinimalQuaternionMetadata32(fNames);
            using var _md = md;
            using var _img = image;

            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { Mem = mem, RspDelta = 40 };
            var slots = new StructSlotTable(regs);
            var reader = new OperandReader(regs, slots, mem, null!, corlib);
            var ctx = new EmitContext(body.Instructions, module, stubs.GetModule(0).Intrinsics);

            var qKey = regs.SlotKey(0);
            regs.SetSlot(qKey, new FloatExpr(1f, single: true), 4);
            regs.SetSlot(qKey + 4, new FloatExpr(2f, single: true), 4);
            regs.SetSlot(qKey + 8, new FloatExpr(3f, single: true), 4);
            regs.SetSlot(qKey + 12, new FloatExpr(4f, single: true), 4);

            var movupsIns = Assemble32(a =>
            {
                a.movups(xmm0, __[esp]);
                a.ret();
            })[0];

            var loaded = Assert.IsType<PackedFloat4Expr>(reader.Read(movupsIns, 1));
            Assert.Equal(1f, Assert.IsType<FloatExpr>(loaded.Lane0).Value);
            Assert.Equal(2f, Assert.IsType<FloatExpr>(loaded.Lane1).Value);
            Assert.Equal(3f, Assert.IsType<FloatExpr>(loaded.Lane2).Value);
            Assert.Equal(4f, Assert.IsType<FloatExpr>(loaded.Lane3).Value);

            var qLocal = regs.NewLocal(qSig);
            var pred = new NativeBlock { Start = 0, End = 1, Va = BaseVa };
            var join = new NativeBlock { Start = 1, End = 2, Va = BaseVa + 4 };
            var otherPred = new NativeBlock { Start = 2, End = 3, Va = BaseVa + 8 };
            pred.Successors.Add(join);
            otherPred.Successors.Add(join);
            join.Predecessors.Add(pred);
            join.Predecessors.Add(otherPred);
            pred.LiveOut.Add(Register.XMM0);
            otherPred.LiveOut.Add(Register.XMM0);
            join.LiveIn.Add(Register.XMM0);

            regs.EnterBlock(otherPred, isEntry: false);
            regs.Set(Register.XMM0, new LocalExpr(qLocal));
            regs.SpillLiveOut(ctx, otherPred);
            regs.EnterBlock(join, isEntry: false);
            Assert.IsType<LocalExpr>(regs.Get(Register.XMM0));

            var ilBefore = body.Instructions.Count;
            regs.EnterBlock(pred, isEntry: false);
            regs.Set(Register.XMM0, loaded);
            regs.SpillLiveOut(ctx, pred);

            var emitted = body.Instructions.Skip(ilBefore).ToList();
            var stflds = emitted.Where(i => i.OpCode == CilOpCodes.Stfld).ToList();
            Assert.Equal(4, stflds.Count);
            Assert.Equal(fNames, stflds.Select(i => ((IFieldDescriptor)i.Operand!).Name!.ToString()).ToArray());
            Assert.DoesNotContain(emitted, i => i.OpCode == CilOpCodes.Initobj);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(false, false)]
    public void BridgeCastRecovery_UnwrapsConcreteUnannotatedPropertyReceiver_AndKeepsErasedReceiver(
        bool concreteReceiver, bool shouldUnwrap)
    {
        var compilation = LoadSelfCompilation(out var pe);
        using var _pe = pe;
        var objType = compilation.FindType(KnownTypeCode.Object);
        var charType = compilation.FindType(KnownTypeCode.Char);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var erasedEventDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == "GuardEventBase" && t.TypeParameterCount == 1);
        var erasedEventType = new ParameterizedType(erasedEventDef, [objType]);
        var erasedRemove = erasedEventType.GetMethods(m => m.Name == "RemoveListener").Single();
        var holderType = compilation.MainModule.TypeDefinitions.Single(
            t => t.Name == (concreteReceiver ? nameof(GuardConcreteHolder) : nameof(GuardErasedHolder)));
        var concreteActionDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == "GuardAction" && t.TypeParameterCount == 2);
        var concreteActionType = new ParameterizedType(concreteActionDef, [charType, intType]);
        var erasedActionDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == "GuardAction" && t.TypeParameterCount == 1);

        var handler = new IdentifierExpression("handler");
        handler.AddAnnotation(new ResolveResult(holderType));
        // Deliberately unannotated property read, mirroring InlinedGetterRestorer output.
        var propRead = new MemberReferenceExpression(handler, "onCharacterSelection");
        var member = new MemberReferenceExpression(propRead, "RemoveListener");
        member.AddAnnotation(new MemberResolveResult(null, erasedRemove));

        var delegateAst = new SimpleType("GuardAction");
        delegateAst.TypeArguments.Add(new PrimitiveType("char"));
        delegateAst.TypeArguments.Add(new PrimitiveType("int"));
        var creation = new ObjectCreateExpression(delegateAst, new IdentifierExpression("OnCharacterSelection"));
        creation.AddAnnotation(new ResolveResult(concreteActionType));

        var erasedDelegateAst = new SimpleType("GuardAction");
        erasedDelegateAst.TypeArguments.Add(new PrimitiveType("object"));
        erasedDelegateAst.AddAnnotation(new TypeResolveResult(new ParameterizedType(erasedActionDef, [objType])));

        var bridgeCast = new CastExpression(erasedDelegateAst,
            new CastExpression(new PrimitiveType("object"), creation));
        var tree = Tree(new ExpressionStatement(new InvocationExpression(member, bridgeCast)));

        BridgeCastRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Equal(!shouldUnwrap, output.Contains("GuardAction<object>", StringComparison.Ordinal));
        Assert.Contains("new GuardAction<char, int>(OnCharacterSelection)", output);
    }

    [Fact]
    public void Win32CdeclOutgoingArgGuard_StopsAtEntryFrameBoundary_WhenRspDeltaPositive()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var module = new ModuleDefinition("Win32GuardCdecl", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            var sink = new DiagnosticCollector(new LoggerConfiguration().CreateLogger());
            using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var sym = new NativeSymbolizer(null!, null!, reg, null!, null!);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);
            var dispatcher = new CallDispatcher(sym, emitter, regs, sink, va => new DiagnosticLocation { VirtualAddress = va });

            // Incoming caller arguments sit at entry-relative slots >= 0.
            regs.RspDelta = 0;
            regs.SetSlot(0, new ConstExpr(111, ValueKind.I4), 4);
            regs.SetSlot(4, new ConstExpr(222, ValueKind.I4), 4);
            // Simulate a 1-arg cdecl push: outgoing slot 0 is at key = -4, next slot hits key = 0 (>= 0).
            regs.RspDelta = 4;
            regs.SetSlot(regs.SlotKey(0), new ConstExpr(77, ValueKind.I4), 4);

            var evidenceMethod = typeof(CallDispatcher).GetMethod("NativeArgumentEvidence", BindingFlags.Instance | BindingFlags.NonPublic)!;
            var args = Assert.IsAssignableFrom<IReadOnlyList<IcfNativeArgument?>>(evidenceMethod.Invoke(dispatcher, null));

            Assert.NotNull(args[0]);
            var first = args[0]!.Value;
            Assert.True(first.IsConstant);
            Assert.Equal(77, first.ConstantValue);
            for (var i = 1; i < args.Count; i++)
                Assert.Null(args[i]);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32StackAddrPlaceholder_ResolvesScalarParamSlot_AndFrameRelativeLea()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var module = new ModuleDefinition("Win32GuardStackAddr", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            var sink = new DiagnosticCollector(new LoggerConfiguration().CreateLogger());
            using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var sym = new NativeSymbolizer(null!, null!, reg, null!, null!);
            var reader = new OperandReader(regs, slots, mem, sym, corlib);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);

            var method = new MethodDefinition("Validate", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public,
                MethodSignature.CreateInstance(corlib.Char, [corlib.Char]));
            var charArg = new ArgExpr(method.Parameters[0], corlib.Char);
            regs.SetSlot(16, charArg, 2);
            regs.RspDelta = 24;

            var ins = Assemble32(a =>
            {
                a.lea(eax, __[esp + 0x28]);
                a.lea(edx, __[ebp + 8]);
                a.movzx(eax, __word_ptr[edx]);
                a.ret();
            });

            var espAddr = Assert.IsType<StackAddrPlaceholder>(reader.AddressOf(ins[0]));
            Assert.Equal(16, espAddr.Key);

            regs.Set(Register.EBP, new StackAddrPlaceholder(8));
            var ebpAddr = Assert.IsType<StackAddrPlaceholder>(reader.AddressOf(ins[1]));
            Assert.Equal(16, ebpAddr.Key);

            regs.Set(Register.EDX, ebpAddr);
            var loaded = reader.Read(ins[2], 1);
            Assert.Same(charArg, loaded);

            regs.SetSlot(regs.SlotKey(0), new StackAddrPlaceholder(16), 4);
            regs.SetSlot(regs.SlotKey(4), new ConstExpr(0, ValueKind.I4), 4);
            Assert.Equal(corlib.Char, emitter.ReceiverType());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void ReinterpretFixups_Offset32ArrayDataAndReadCursor_RefusesOn32Bit_FoldsOn64Bit()
    {
        var compilation = LoadSelfCompilation(out var pe);
        using var _pe = pe;
        var ushortType = compilation.FindType(KnownTypeCode.UInt16);
        var ushortArrayType = new ICSharpCode.Decompiler.TypeSystem.ArrayType(compilation, ushortType, 1);

        SyntaxTree BuildOffset32Tree()
        {
            // Pattern 1: ushort[] copy = NativeIntrinsics.Reinterpret<ushort[]>(NativeIntrinsics.Reinterpret<nint>(arr) + 32);
            var arr1 = new IdentifierExpression("arr");
            arr1.AddAnnotation(new ResolveResult(ushortArrayType));
            var inner1 = NativeIntrinsicsAst.Reinterpret(new PrimitiveType("nint"), arr1);
            var add1 = new BinaryOperatorExpression(inner1, BinaryOperatorType.Add, new PrimitiveExpression(32));
            var targetArrayAst = new PrimitiveType("ushort").MakeArrayType();
            targetArrayAst.AddAnnotation(new TypeResolveResult(ushortArrayType));
            var outer1 = NativeIntrinsicsAst.Reinterpret(targetArrayAst, add1);
            var decl1 = new VariableDeclarationStatement(new PrimitiveType("ushort").MakeArrayType(), "copy", outer1);

            // Pattern 2: nint cur = NativeIntrinsics.Reinterpret<nint>(arr) + 32; ushort ch = *(ushort*)cur; cur += 2; i++;
            var arr2 = new IdentifierExpression("arr");
            arr2.AddAnnotation(new ResolveResult(ushortArrayType));
            var inner2 = NativeIntrinsicsAst.Reinterpret(new PrimitiveType("nint"), arr2);
            var add2 = new BinaryOperatorExpression(inner2, BinaryOperatorType.Add, new PrimitiveExpression(32));
            var declCur = new VariableDeclarationStatement(new SimpleType("nint"), "cur", add2);
            var deref = new UnaryOperatorExpression(
                UnaryOperatorType.Dereference,
                new CastExpression(new PrimitiveType("ushort").MakePointerType(), new IdentifierExpression("cur")));
            var declCh = new VariableDeclarationStatement(new PrimitiveType("ushort"), "ch", deref);
            var stride = new ExpressionStatement(
                new AssignmentExpression(new IdentifierExpression("cur"), AssignmentOperatorType.Add, new PrimitiveExpression(2)));
            var inc = new ExpressionStatement(
                new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("i")));

            return Tree(decl1, declCur, declCh, stride, inc);
        }

        var tree32 = BuildOffset32Tree();
        ReinterpretFixups.Apply(tree32, is64Bit: false);
        var out32 = Render(tree32);
        Assert.Contains("Reinterpret<ushort[]>", out32);
        Assert.Contains("+ 32", out32);
        Assert.Contains("*(ushort*)cur", out32);
        Assert.DoesNotContain("arr[i]", out32);

        var tree64 = BuildOffset32Tree();
        ReinterpretFixups.Apply(tree64, is64Bit: true);
        var out64 = Render(tree64);
        Assert.Contains("ushort[] copy = arr;", out64);
        Assert.Contains("ushort ch = arr[i];", out64);
        Assert.DoesNotContain("Reinterpret<ushort[]>", out64);
        Assert.DoesNotContain("*(ushort*)cur", out64);
    }

    [Fact]
    public void ReinterpretFixups_StringReadCursor_FoldsOn64Bit_DeclinesSignedAndWrongOffset()
    {
        var compilation = LoadSelfCompilation(out var pe);
        using var _pe = pe;
        var stringType = compilation.FindType(KnownTypeCode.String);

        SyntaxTree Build(long offset, string castKeyword)
        {
            var text = new IdentifierExpression("text");
            text.AddAnnotation(new ResolveResult(stringType));
            var inner = NativeIntrinsicsAst.Reinterpret(new PrimitiveType("nint"), text);
            var add = new BinaryOperatorExpression(inner, BinaryOperatorType.Add, new PrimitiveExpression(offset));
            var declCur = new VariableDeclarationStatement(new SimpleType("nint"), "cur", add);
            var deref = new UnaryOperatorExpression(
                UnaryOperatorType.Dereference,
                new CastExpression(new PrimitiveType(castKeyword).MakePointerType(), new IdentifierExpression("cur")));
            var declCh = new VariableDeclarationStatement(new PrimitiveType("ushort"), "ch", deref);
            var stride = new ExpressionStatement(
                new AssignmentExpression(new IdentifierExpression("cur"), AssignmentOperatorType.Add, new PrimitiveExpression(2)));
            var inc = new ExpressionStatement(
                new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("i")));
            return Tree(declCur, declCh, stride, inc);
        }

        var folded = Build(20, "ushort");
        ReinterpretFixups.Apply(folded, is64Bit: true);
        Assert.Contains("text[i]", Render(folded));

        var signed = Build(20, "short");
        ReinterpretFixups.Apply(signed, is64Bit: true);
        Assert.DoesNotContain("text[i]", Render(signed));

        var wrongOffset = Build(32, "ushort");
        ReinterpretFixups.Apply(wrongOffset, is64Bit: true);
        Assert.DoesNotContain("text[i]", Render(wrongOffset));
    }

    [Fact]
    public void SharedSetterProof_AcceptsStorePlusMarkingTail_DeclinesOtherShapes()
    {
        static IReadOnlyList<Instruction> Assemble64(Action<Assembler> build)
        {
            var asm = new Assembler(64);
            build(asm);
            using var stream = new MemoryStream();
            asm.Assemble(new StreamCodeWriter(stream), 0x140001000UL);
            var bytes = stream.ToArray();
            var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(bytes), 0x140001000UL);
            var list = new List<Instruction>();
            while (decoder.IP < 0x140001000UL + (ulong)bytes.Length)
                list.Add(decoder.Decode());
            return list;
        }

        var storeAndMarking = Assemble64(a =>
        {
            var done = a.CreateLabel();
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.mov(rax, __qword_ptr[rcx]);
            a.test(rax, rax);
            a.je(done);
            a.shr(rax, 8);
            a.Label(ref done);
            a.ret();
        });
        Assert.Equal((0x18L, 8), CallDispatcher.ProveSharedSetter(storeAndMarking));

        var narrow = Assemble64(a =>
        {
            a.mov(__dword_ptr[rcx + 0x10], edx);
            a.ret();
        });
        Assert.Equal((0x10L, 4), CallDispatcher.ProveSharedSetter(narrow));

        var branchSkipsStore = Assemble64(a =>
        {
            var done = a.CreateLabel();
            a.test(rdx, rdx);
            a.je(done);
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.Label(ref done);
            a.ret();
        });
        Assert.Null(CallDispatcher.ProveSharedSetter(branchSkipsStore));

        var secondStore = Assemble64(a =>
        {
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.mov(__qword_ptr[rcx + 0x20], rdx);
            a.ret();
        });
        Assert.Null(CallDispatcher.ProveSharedSetter(secondStore));

        var wrongValue = Assemble64(a =>
        {
            a.mov(__qword_ptr[rcx + 0x18], rax);
            a.ret();
        });
        Assert.Null(CallDispatcher.ProveSharedSetter(wrongValue));
    }

    [Fact]
    public void Win32ClassInitGuard_AndInlinedCastClass_RecoverCleanlyOnX86()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            // Part A: Class-init guard elision on Win32 x86.
            var classInitIns = Assemble32(a =>
            {
                var skip = a.CreateLabel();
                a.mov(ecx, __dword_ptr[GlobalClassVa]);
                a.cmp(__dword_ptr[ecx + 0x74], 0);
                a.jne(skip);
                a.push(ecx);
                a.call(ClassInitHelperVa);
                a.mov(ecx, __dword_ptr[GlobalClassVa]);
                a.add(esp, 4);
                a.Label(ref skip);
                a.mov(eax, __dword_ptr[ecx + 0x5C]);
                a.ret();
            });

            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            ((Dictionary<ulong, MetadataUsage>)reg.MetadataUsages)[GlobalClassVa] =
                new MetadataUsage(GlobalClassVa, MetadataUsageKind.TypeInfo, 1);
            var initGraph = new BlockGraph(
                classInitIns, reg,
                helperKind: va => va == ClassInitHelperVa ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown,
                returnReg: Register.RAX);

            for (var k = 1; k <= 6; k++)
                Assert.Contains(k, initGraph.Elided);
            Assert.DoesNotContain(7, initGraph.Elided);

            // Part B: Inlined Win32 castclass recovery with trap failure path.
            var castIns = Assemble32(a =>
            {
                var trap = a.CreateLabel();
                a.mov(edx, __dword_ptr[TargetTypeVa]);
                a.mov(eax, __dword_ptr[esi]);
                a.mov(cl, __byte_ptr[eax + (int)InlinedTypeTestRecovery.DefaultTypeHierarchyDepthOffset]);
                a.cmp(cl, __byte_ptr[edx + (int)InlinedTypeTestRecovery.DefaultTypeHierarchyDepthOffset]);
                a.jb(trap);
                a.movzx(ecx, __byte_ptr[edx + (int)InlinedTypeTestRecovery.DefaultTypeHierarchyDepthOffset]);
                a.mov(eax, __dword_ptr[eax + (int)InlinedTypeTestRecovery.DefaultTypeHierarchyOffset]);
                a.cmp(__dword_ptr[eax + ecx * 4 - 4], edx);
                a.jne(trap);
                a.mov(eax, esi);
                a.ret();
                a.Label(ref trap);
                a.int3();
                a.ret();
            });

            var trapVa = castIns.First(i => i.Mnemonic == Mnemonic.Int3).IP;
            var jneIdx = Enumerable.Range(0, castIns.Count).Single(i => castIns[i].Mnemonic == Mnemonic.Jne);
            var castGraph = new BlockGraph(castIns, reg, returnReg: Register.RAX);

            var recovered = InlinedTypeTestRecovery.Recover(
                castGraph,
                va => va == TargetTypeVa ? new MetadataUsage(TargetTypeVa, MetadataUsageKind.TypeInfo, 7) : null,
                isTrapVa: va => va == trapVa);

            Assert.Equal(1, recovered);
            Assert.True(castGraph.TypeTestCasts.TryGetValue(jneIdx, out var cast));
            Assert.Equal(7, cast!.Target.Index);
            Assert.Equal(Register.RSI, cast.Object);
            for (var k = 2; k <= 7; k++)
                Assert.Contains(k, castGraph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void CastFixups_RetargetInvalidValueCasts_PreservesStructToStructUserConversion()
    {
        var compilation = LoadSelfCompilation(out var pe);
        using var _pe = pe;
        var srcConvType = compilation.FindType(typeof(ColorLikeSrc));
        var dstConvType = compilation.FindType(typeof(ColorLikeDst));
        var plainAType = compilation.FindType(typeof(PlainStructA));
        var plainBType = compilation.FindType(typeof(PlainStructB));

        AstType AnnotatedType(string name, IType type)
        {
            var t = new SimpleType(name);
            t.AddAnnotation(new TypeResolveResult(type));
            return t;
        }

        Expression AnnotatedId(string name, IType type)
        {
            var id = new IdentifierExpression(name);
            id.AddAnnotation(new ResolveResult(type));
            return id;
        }

        var tree = Tree(
            new VariableDeclarationStatement(
                AnnotatedType(nameof(ColorLikeDst), dstConvType), "a",
                new CastExpression(AnnotatedType(nameof(ColorLikeDst), dstConvType), AnnotatedId("srcConv", srcConvType))),
            new VariableDeclarationStatement(
                AnnotatedType(nameof(ColorLikeSrc), srcConvType), "b",
                new CastExpression(AnnotatedType(nameof(ColorLikeSrc), srcConvType), AnnotatedId("dstConv", dstConvType))),
            new VariableDeclarationStatement(
                AnnotatedType(nameof(PlainStructB), plainBType), "c",
                new CastExpression(AnnotatedType(nameof(PlainStructB), plainBType), AnnotatedId("srcPlain", plainAType))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        var output = Render(tree);

        Assert.Contains("ColorLikeDst a = (ColorLikeDst)srcConv;", output);
        Assert.Contains("ColorLikeSrc b = (ColorLikeSrc)dstConv;", output);
        Assert.DoesNotContain("Reinterpret<ColorLikeDst>", output);
        Assert.DoesNotContain("Reinterpret<ColorLikeSrc>", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<PlainStructB>(srcPlain)", output);
    }

    private sealed class TestImage32(byte[]? data = null) : IBinaryImage
    {
        private readonly byte[] _data = data ?? [];
        public string Path => "empty32.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X86;
        public bool Is64Bit => false;
        public ulong ImageBase => 0x10000000;
        public IReadOnlyList<BinarySection> Sections => _data.Length == 0
            ? []
            : [new BinarySection(".rdata", 0x1000, (ulong)_data.Length, 0, _data.Length,
                IsExecutable: false, IsWritable: false, IsReadable: true)];
        public ReadOnlyMemory<byte> Data => _data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            if (_data.Length > 0 && rva >= 0x1000 && rva - 0x1000 < (ulong)_data.Length)
            {
                fileOffset = (long)(rva - 0x1000);
                return true;
            }
            fileOffset = 0;
            return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
