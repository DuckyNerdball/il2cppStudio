using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic regression tests for post-merge PR #23 fixes:
/// signed-only <c>Interlocked</c> atomics, <c>Expr.TypeToken</c> on <c>WriteBarrier</c> array stores,
/// non-void erased placeholder replacement in <c>RepairRefReadonlyAndInAssignments</c>,
/// <c>RCX</c>/<c>RDX</c> clobber rejection in <c>ProveSharedSetter</c>, and <c>Expr.Children</c> completeness.
/// </summary>
public sealed class Pr23PostMergeTests
{
    [Fact]
    public void TryAtomicLocation_AcceptsSignedIntAndLong_DeclinesUnsigned()
    {
        var module = new ModuleDefinition("AtomicSignedOnly", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var ops = new OperandReader(regs, slots, mem, null!, corlib);
        var writer = new OperandWriter(regs, slots, mem);
        var idioms = new ScalarIdioms(regs, ops, writer, corlib, null!, mem);
        var translators = new InstructionTranslators(regs, ops, writer, corlib, idioms);

        var method = typeof(InstructionTranslators).GetMethod("TryAtomicLocation",
            BindingFlags.NonPublic | BindingFlags.Instance)!;

        // Synthesize a 4-byte `lock xadd [rcx], eax` and 8-byte `lock xadd [rcx], rax`.
        var ins32 = Assemble64(a => a.@lock.xadd(__dword_ptr[rcx], eax))[0];
        var ins64 = Assemble64(a => a.@lock.xadd(__qword_ptr[rcx], rax))[0];

        bool Check(TypeSignature fieldType, Instruction ins)
        {
            var local = new CilLocalVariable(fieldType);
            regs.Set(Register.RCX, new AddressExpr(new LocalExpr(local)));
            object?[] args = [ins, false, null, null, ValueKind.I4];
            return (bool)method.Invoke(translators, args)!;
        }

        Assert.True(Check(corlib.Int32, ins32));
        Assert.False(Check(corlib.UInt32, ins32));
        Assert.True(Check(corlib.Int64, ins64));
        Assert.False(Check(corlib.UInt64, ins64));
    }

    [Fact]
    public void WriteBarrier_EmitPlaceStore_UsesTypeTokenForNestedArrayAndGenericElement()
    {
        var module = new ModuleDefinition("StelemToken", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib) { RspDelta = 64 };
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        var map = new RuntimeHelperMap();
        var emitter = new RuntimeHelperEmitter(map, null!, module, regs, null!, null, null);

        // string[] element inside string[][]
        var stringArrayType = new SzArrayTypeSignature(corlib.String);
        var arrLocal = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(stringArrayType)));
        var idxLocal = new LocalExpr(regs.NewLocal(corlib.Int32));
        var valLocal = new LocalExpr(regs.NewLocal(stringArrayType));
        var place = new ArrayElementExpr(arrLocal, idxLocal, stringArrayType);

        var emitPlaceStore = typeof(RuntimeHelperEmitter).GetMethod("EmitPlaceStore",
            BindingFlags.NonPublic | BindingFlags.Instance)!;
        emitPlaceStore.Invoke(emitter, [ctx, place, valLocal]);

        var stelem = Assert.Single(body.Instructions, i => i.OpCode == CilOpCodes.Stelem);
        Assert.NotNull(stelem.Operand);
        var spec = Assert.IsType<TypeSpecification>(stelem.Operand);
        Assert.Equal(stringArrayType.FullName, spec.Signature!.FullName);

        // Generic instantiation List<int> element inside List<int>[]
        body.Instructions.Clear();
        var listDef = new TypeReference(module, corlib.CorLibScope, "System.Collections.Generic", "List`1");
        var listOfInt = new GenericInstanceTypeSignature(listDef, isValueType: false, [corlib.Int32]);
        var listArrLocal = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(listOfInt)));
        var listValLocal = new LocalExpr(regs.NewLocal(listOfInt));
        var listPlace = new ArrayElementExpr(listArrLocal, idxLocal, listOfInt);

        emitPlaceStore.Invoke(emitter, [ctx, listPlace, listValLocal]);

        var listStelem = Assert.Single(body.Instructions, i => i.OpCode == CilOpCodes.Stelem);
        Assert.NotNull(listStelem.Operand);
        var listSpec = Assert.IsType<TypeSpecification>(listStelem.Operand);
        Assert.Equal(listOfInt.FullName, listSpec.Signature!.FullName);
    }

    private sealed class PlaceholderFixture
    {
        public static int Pick(List<string> items) => items?.Count ?? 0;
        public static void Fill(List<string> items) { }
    }

    [Fact]
    public void RepairRefReadonlyAndInAssignments_ReplacesWithNullOnNonVoidRequiredArg()
    {
        using var pe = new PEFile(typeof(Pr23PostMergeTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixtureType = compilation.FindType(typeof(PlaceholderFixture));
        var pickMethod = fixtureType.GetMethods(m => m.Name == nameof(PlaceholderFixture.Pick)).Single();
        var fillMethod = fixtureType.GetMethods(m => m.Name == nameof(PlaceholderFixture.Fill)).Single();

        CastExpression ErasedListNull() =>
            new(new SimpleType("List", new PrimitiveType("object")), new NullReferenceExpression());

        // Non-void method in value position, argIndex < Parameters.Count -> replace with `null`, do NOT remove!
        var pickCall = new InvocationExpression(new IdentifierExpression("Pick"), ErasedListNull());
        pickCall.AddAnnotation(new InvocationResolveResult(new ResolveResult(fixtureType), pickMethod));
        var pickTree = new SyntaxTree();
        pickTree.Members.Add(new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("int"),
            Body = new BlockStatement { new ReturnStatement(pickCall) },
        });
        CompileFixups.RepairRefReadonlyAndInAssignments(pickTree);
        Assert.Single(pickCall.Arguments);
        Assert.IsType<NullReferenceExpression>(pickCall.Arguments.Single());

        // Extra argument beyond Parameters.Count in value position -> remove!
        var extraCall = new InvocationExpression(
            new IdentifierExpression("Pick"),
            new NullReferenceExpression(),
            ErasedListNull());
        extraCall.AddAnnotation(new InvocationResolveResult(new ResolveResult(fixtureType), pickMethod));
        var extraTree = new SyntaxTree();
        extraTree.Members.Add(new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("int"),
            Body = new BlockStatement { new ReturnStatement(extraCall) },
        });
        CompileFixups.RepairRefReadonlyAndInAssignments(extraTree);
        Assert.Single(extraCall.Arguments);

        // Void method in value position -> remove!
        var fillCall = new InvocationExpression(new IdentifierExpression("Fill"), ErasedListNull());
        fillCall.AddAnnotation(new InvocationResolveResult(new ResolveResult(fixtureType), fillMethod));
        var fillTree = new SyntaxTree();
        fillTree.Members.Add(new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("int"),
            Body = new BlockStatement { new ReturnStatement(fillCall) },
        });
        CompileFixups.RepairRefReadonlyAndInAssignments(fillTree);
        Assert.Empty(fillCall.Arguments);
    }

    [Fact]
    public void ProveSharedSetter_AcceptsValidSetterAndDeclinesRcxOrRdxClobber()
    {
        var valid = Assemble64(a =>
        {
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.ret();
        });
        Assert.Equal((0x18L, 8), CallDispatcher.ProveSharedSetter(valid));

        var zeroRdx = Assemble64(a =>
        {
            a.xor(edx, edx);
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.ret();
        });
        Assert.Null(CallDispatcher.ProveSharedSetter(zeroRdx));

        var clobberRcx = Assemble64(a =>
        {
            a.mov(rcx, r8);
            a.mov(__qword_ptr[rcx + 0x18], rdx);
            a.ret();
        });
        Assert.Null(CallDispatcher.ProveSharedSetter(clobberRcx));
    }

    [Fact]
    public void WriteBarrierStoreBody_AcceptsSetFieldAndDeclinesMarkOnlyBarrier()
    {
        var win64Store = Assemble64(a =>
        {
            a.mov(__qword_ptr[rcx], rdx);
            a.jmp(0x180002000UL);
        });
        Assert.True(RuntimeHelperMap.IsWriteBarrierStoreInstructions(win64Store, NativeAbi.Win64));

        var sysVStore = Assemble64(a =>
        {
            a.mov(__qword_ptr[rdi], rsi);
            a.jmp(0x180002000UL);
        });
        Assert.True(RuntimeHelperMap.IsWriteBarrierStoreInstructions(sysVStore, NativeAbi.SysV));

        var win64MarkOnly = Assemble64(a =>
        {
            var done = a.CreateLabel();
            a.cmp(__dword_ptr[r8 + 0x100], 0);
            a.mov(r8, rcx);
            a.je(done);
            a.Label(ref done);
            a.ret();
        });
        Assert.False(RuntimeHelperMap.IsWriteBarrierStoreInstructions(win64MarkOnly, NativeAbi.Win64));
    }

    [Fact]
    public void AllExprSubclassesWithChildExprFields_OverrideChildren()
    {
        var coreAsm = typeof(Expr).Assembly;
        var exprType = typeof(Expr);
        var offenders = new List<string>();
        foreach (var t in coreAsm.GetTypes())
        {
            if (t.IsAbstract || !exprType.IsAssignableFrom(t)) continue;
            var childrenProp = t.GetProperty("Children", BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public);
            if (childrenProp?.DeclaringType == t) continue;

            var fields = t.GetFields(BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.DeclaredOnly);
            foreach (var f in fields)
            {
                if (f.Name.StartsWith("<", StringComparison.Ordinal) && f.Name.EndsWith("BackingField", StringComparison.Ordinal))
                    continue;
                if (HoldsExpr(f.FieldType))
                    offenders.Add($"{t.FullName}.{f.Name} ({f.FieldType.Name})");
            }
            var props = t.GetProperties(BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.DeclaredOnly);
            foreach (var p in props)
            {
                if (p.Name == "Children") continue;
                if (HoldsExpr(p.PropertyType))
                    offenders.Add($"{t.FullName}.{p.Name} ({p.PropertyType.Name})");
            }
        }
        Assert.Empty(offenders);
    }

    private static bool HoldsExpr(Type type)
    {
        if (typeof(Expr).IsAssignableFrom(type)) return true;
        if (type.IsArray && HoldsExpr(type.GetElementType()!)) return true;
        if (type.IsGenericType)
        {
            foreach (var arg in type.GetGenericArguments())
                if (typeof(Expr).IsAssignableFrom(arg)) return true;
        }
        return false;
    }

    private static List<Instruction> Assemble64(Action<Assembler> build, ulong va = 0x180001000UL)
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
}
