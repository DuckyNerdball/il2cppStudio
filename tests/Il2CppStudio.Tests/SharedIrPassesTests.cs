using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class SharedIrPassesTests
{
    private static ModuleDefinition CreateScratchModule(out TypeReference vec2, out TypeReference vec3, out TypeReference quat)
    {
        var mod = new ModuleDefinition("TestMod", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var unityRef = new AssemblyReference("UnityEngine.CoreModule", new Version(0, 0, 0, 0));
        vec2 = new TypeReference(mod, unityRef, "UnityEngine", "Vector2");
        vec3 = new TypeReference(mod, unityRef, "UnityEngine", "Vector3");
        quat = new TypeReference(mod, unityRef, "UnityEngine", "Quaternion");
        return mod;
    }

    [Fact]
    public void PackedFloatHelpers_EmitsVectorCtors_ForVector2Vector3AndQuaternion()
    {
        var mod = CreateScratchModule(out var vec2, out var vec3, out var quat);
        var dummyType = new TypeDefinition("Dummy", "Native", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
        var dummyMethod = new MethodDefinition("Noop",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(mod.CorLibTypeFactory.Void));
        var intrinsics = new NativeIntrinsics
        {
            Type = dummyType,
            Asm = dummyMethod,
            Stmt = dummyMethod,
            CallNative = dummyMethod,
            Reinterpret = dummyMethod,
            AsRef = dummyMethod,
        };

        var body2 = new CilMethodBody();
        var ctx2 = new EmitContext(body2.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx2, vec2.ToTypeSignature(isValueType: true),
            [new FloatExpr(1f, true), new FloatExpr(2f, true)]));
        Assert.Equal(CilCode.Newobj, body2.Instructions[^1].OpCode.Code);

        var body3 = new CilMethodBody();
        var ctx3 = new EmitContext(body3.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx3, vec3.ToTypeSignature(isValueType: true),
            [new FloatExpr(1f, true), new FloatExpr(2f, true), new FloatExpr(3f, true)]));
        Assert.Equal(CilCode.Newobj, body3.Instructions[^1].OpCode.Code);
        Assert.Equal(4, body3.Instructions.Count);

        var body4 = new CilMethodBody();
        var ctx4 = new EmitContext(body4.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx4, quat.ToTypeSignature(isValueType: true),
            [new FloatExpr(0f, true), new FloatExpr(0f, true), new FloatExpr(0f, true), new FloatExpr(1f, true)]));
        Assert.Equal(CilCode.Newobj, body4.Instructions[^1].OpCode.Code);
        Assert.Equal(5, body4.Instructions.Count);
    }

    [Fact]
    public void PackedFloatHelpers_LoadsPackedFloatPairsAndQuads_FromStackSlots()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var single = mod.CorLibTypeFactory.Single;

        var slots = new Dictionary<long, Expr>
        {
            [0] = new FloatExpr(1.5f, true),
            [4] = new ConstExpr(BitConverter.SingleToInt32Bits(2.5f), ValueKind.I4),
            [8] = new FloatExpr(3.5f, true),
            [12] = new FloatExpr(4.5f, true),
        };

        var p2 = Assert.IsType<PackedFloatsExpr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(slots, 0, 8, single));
        Assert.Equal(ValueKind.R4, p2.Lane0.Kind);
        Assert.Equal(ValueKind.R4, p2.Lane1.Kind);

        var p4 = Assert.IsType<PackedFloat4Expr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(slots, 0, 16, single));
        Assert.Equal(ValueKind.R4, p4.Lane3.Kind);

        var halfPacked = new Dictionary<long, Expr>
        {
            [0] = new PackedFloatsExpr(new FloatExpr(1f, true), new FloatExpr(2f, true), single),
            [8] = new PackedFloatsExpr(new FloatExpr(3f, true), new FloatExpr(4f, true), single),
        };
        var combined = Assert.IsType<PackedFloat4Expr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(halfPacked, 0, 16, single));
        Assert.Equal(1d, Assert.IsType<FloatExpr>(combined.Lane0).Value);
        Assert.Equal(4d, Assert.IsType<FloatExpr>(combined.Lane3).Value);
    }

    [Fact]
    public void JoinPhiHelpers_ReconcilesTypesAndZeroBranchFacts()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var corlib = mod.CorLibTypeFactory;

        var strOrNull = JoinPhiHelpers.ChooseSlotPhiType([new StringExpr("hi", corlib.String), new ConstExpr(0, ValueKind.I8)], corlib, null);
        Assert.Equal(corlib.String.FullName, strOrNull?.FullName);

        var floatOrConst = JoinPhiHelpers.ChooseSlotPhiType([new FloatExpr(1f, true), new ConstExpr(0x3F800000, ValueKind.I4)], corlib, null);
        Assert.Equal(corlib.Single.FullName, floatOrConst?.FullName);

        var boolOrCmp = JoinPhiHelpers.ChooseSlotPhiType([new CompareExpr(Condition.Eq, new ConstExpr(1, ValueKind.I4), new ConstExpr(1, ValueKind.I4)), new ConstExpr(0, ValueKind.I4)], corlib, null);
        Assert.NotNull(boolOrCmp);

        var zRef = Assert.IsType<ConstExpr>(JoinPhiHelpers.ZeroBranchFact(new StringExpr("a", corlib.String), isZeroBranch: true));
        Assert.Equal(ValueKind.Ref, zRef.Kind);
        var zFloat = Assert.IsType<FloatExpr>(JoinPhiHelpers.ZeroBranchFact(new FloatExpr(2f, true), isZeroBranch: true));
        Assert.Equal(0d, zFloat.Value);
        Assert.Null(JoinPhiHelpers.ZeroBranchFact(new ConstExpr(5, ValueKind.I4), isZeroBranch: false));
    }

    [Fact]
    public void Arm64Fixture_DecompilesVectorAndBranchMethodsCleanly_WhenPresent()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");
        var arm64Dir = Path.Combine(root, "testdata", "template il2cpp 6000.3 win arm64");
        if (!Directory.Exists(arm64Dir)) Assert.Skip($"ARM64 fixture not found at '{arm64Dir}'.");

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(arm64Dir, sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        var cameraType = ws.FindTypes("CameraScript").Single();
        var lateUpdate = cameraType.Methods.First(m => m.Name == "LateUpdate");
        var cs = ws.Render(cameraType, lateUpdate, CodeView.CSharp);
        Assert.Contains("LateUpdate", cs);
        Assert.DoesNotContain("Unsupported", cs);
        Assert.False(sink.HasErrors);
    }
}
