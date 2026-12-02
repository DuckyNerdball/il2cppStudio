using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>Loads the Win32 (x86) test build once when present under testdata/.</summary>
public sealed class Win32BuildFixture : IDisposable
{
    public static string? BuildPath => TemplateBuildFixture.RepositoryRoot is null
        ? null
        : Path.Combine(TemplateBuildFixture.RepositoryRoot, "testdata", "template il2cpp 6000.3 win32");

    private readonly Lazy<Il2CppWorkspace?> _workspace;
    public DiagnosticCollector Sink { get; } = new(new Serilog.LoggerConfiguration().CreateLogger());

    public Win32BuildFixture()
    {
        _workspace = new Lazy<Il2CppWorkspace?>(() =>
        {
            if (BuildPath is null || !Directory.Exists(BuildPath)) return null;
            var ws = Il2CppWorkspace.Load(BuildPath, Sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
            WorkspaceSetup.Attach(ws);
            return ws;
        });
    }

    public Il2CppWorkspace Workspace => _workspace.Value ?? throw SkipException();

    private static Exception SkipException()
    {
        Assert.Skip($"Win32 test build not found at '{BuildPath ?? "<no repository root>"}'.");
        return new InvalidOperationException("unreachable");
    }

    public void Dispose()
    {
        if (_workspace.IsValueCreated) _workspace.Value?.Dispose();
    }
}

[CollectionDefinition(Name)]
public sealed class Win32BuildCollection : ICollectionFixture<Win32BuildFixture>
{
    public const string Name = "template il2cpp win32";
}

/// <summary>Regression tests for Win32 (PE X86, cdecl, x87/SSE, metadata v39) decompilation fidelity.</summary>
[Collection(Win32BuildCollection.Name)]
public sealed class Win32LiftingTests(Win32BuildFixture fx)
{
    private string Render(string type, string? method = null)
    {
        var ws = fx.Workspace;
        var t = ws.FindTypes(type).Single();
        return ws.Render(t, method is null ? null : t.Methods.First(m => m.Name == method), CodeView.CSharp);
    }

    [Fact]
    public void Binary_IsPeX86_WithWin32Abi()
    {
        var ws = fx.Workspace;
        Assert.Equal(BinaryFormat.PE, ws.Binary!.Format);
        Assert.Equal(CpuArchitecture.X86, ws.Binary.Architecture);
    }

    [Fact]
    public void X87_FloatReturn_Timers_LiftCleanly()
    {
        var youWon = Render("YouWonScript", "Update");
        Assert.Contains("delay -= Time.deltaTime;", youWon);
        Assert.Contains("delay <= 0f", youWon);
        Assert.DoesNotContain("if (0f >=", youWon);

        var gameOver = Render("GameOverScript", "Update");
        Assert.Contains("delay -= Time.deltaTime;", gameOver);
        Assert.Contains("delay <= -5f", gameOver);
    }

    [Fact]
    public void JumpTables_And_StackBoxedEnumToString_Recover()
    {
        var mouse = Render("ControlsMenu", "FormatMouseText");
        Assert.Contains("Left Mouse Button", mouse);
        Assert.Contains("Right Mouse Button", mouse);
        Assert.Contains("Middle Mouse Button", mouse);
        Assert.DoesNotContain("NativeIntrinsics", mouse);

        var keyText = Render("ControlsMenu", "FormatKeyText");
        Assert.DoesNotContain("NativeIntrinsics", keyText);

        var display = Render("InputManager", "KeyCodeToDisplayString");
        Assert.DoesNotContain("NativeIntrinsics", display);
    }

    [Fact]
    public void TailCalls_RecoverReceiversCleanly()
    {
        var reset = Render("ControlsMenu", "ResetToDefaults");
        Assert.Contains("UpdateAllButtonTexts();", reset);
        Assert.DoesNotContain("NativeIntrinsics", reset);

        var prize = Render("FirstPrizeScript", "OnTriggerEnter");
        Assert.Contains("agent.autoBraking = false;", prize);
        Assert.DoesNotContain("NativeIntrinsics", prize);

        var jumpRope = Render("JumpRopeScript", "Success");
        Assert.Contains(".DeactivateJumpRope();", jumpRope);
        Assert.DoesNotContain("NativeIntrinsics", jumpRope);
    }

    [Fact]
    public void StringEmpty_ArrayElementRebase_And_ZeroBranchFallthrough_Recover()
    {
        var detention = Render("DetentionTextScript", "Update");
        Assert.Contains("string.Empty", detention);
        Assert.DoesNotContain("NativeIntrinsics", detention);

        var btn = Render("MathGameScript", "ButtonPress");
        Assert.Contains("string.Empty", btn);
        Assert.DoesNotContain("NativeIntrinsics", btn);

        var newProblem = Render("MathGameScript", "NewProblem");
        Assert.DoesNotContain("NativeIntrinsics", newProblem);

        var collect = Render("GameControllerScript", "CollectItem");
        Assert.DoesNotContain("NativeIntrinsics", collect);

        var bully = Render("BullyScript", "OnTriggerEnter");
        Assert.DoesNotContain("Reinterpret<float>", bully);
    }

    [Fact]
    public void ScopeCleanup_And_InterfaceDispatch_EliminateCallNative()
    {
        var debug = Render("DebugScript", "Update");
        Assert.DoesNotContain("CallNative", debug);

        var input = Render("InputManager", "UpdateSimulatedKeys");
        Assert.DoesNotContain("CallNative", input);
    }

    [Fact]
    public void Coroutines_And_OpenGenericSingleton_Recover()
    {
        var singleton = Render("Singleton`1");
        Assert.Contains("Instance", singleton);
        Assert.Contains("Awake", singleton);
        Assert.Contains("Init", singleton);
    }
}
