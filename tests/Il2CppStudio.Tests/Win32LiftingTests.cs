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
        Assert.Contains("delay -= Time.deltaTime", youWon);
        Assert.Contains("<= 0f", youWon);
        Assert.DoesNotContain("if (0f >=", youWon);

        var gameOver = Render("GameOverScript", "Update");
        Assert.Contains("delay -= Time.deltaTime", gameOver);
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
        Assert.DoesNotContain("NativeIntrinsics", bully);
    }

    [Fact]
    public void AssemblyCSharp_Export_HasZeroErrorLogEntries()
    {
        var ws = fx.Workspace;
        var tempDir = Path.Combine(Path.GetTempPath(), $"il2cpp_test_win32_{Guid.NewGuid():N}");
        try
        {
            var summary = ExportService.ExportAll(
                ws,
                tempDir,
                includeIl: false,
                filter: a => string.Equals(Path.GetFileNameWithoutExtension(a.Name), "Assembly-CSharp", StringComparison.OrdinalIgnoreCase));
            Assert.Single(summary.Assemblies);
            var errLog = Path.Combine(tempDir, "Assembly-CSharp_Error_Logs.txt");
            Assert.False(File.Exists(errLog), File.Exists(errLog) ? File.ReadAllText(errLog) : string.Empty);
        }
        finally
        {
            if (Directory.Exists(tempDir)) Directory.Delete(tempDir, recursive: true);
        }
    }

    [Fact]
    public void CrtMathConventions_And_MixedMovq_RecoverCleanly()
    {
        var pickupAnim = Render("PickupAnimationScript", "Update");
        Assert.Contains("Math.Sin(", pickupAnim);
        Assert.Contains("new Vector3(0f,", pickupAnim);
        Assert.DoesNotContain("default(Vector3)", pickupAnim);

        var bullyActivate = Render("BullyScript", "Activate");
        Assert.Contains("magnitude < 20f", bullyActivate);
        Assert.DoesNotContain("Math.Sqrt(0", bullyActivate);

        var prizeUpdate = Render("FirstPrizeScript", "Update");
        Assert.Contains("Math.Atan2(", prizeUpdate);
        Assert.DoesNotContain("((Component)null)", prizeUpdate);
        Assert.Contains("transform.LookAt(", prizeUpdate);
        Assert.Contains("turnSpeed", prizeUpdate);
        Assert.DoesNotContain("default(Vector3)", prizeUpdate);

        var spriteUpdate = Render("FirstPrizeSpriteScript", "Update");
        Assert.Contains("Math.Atan2(", spriteUpdate);
        Assert.DoesNotContain("Math.Atan2(0", spriteUpdate);
    }

    [Fact]
    public void TailMergedBranchConstants_And_EflagsAcrossX87Fstp_RecoverCleanly()
    {
        var startGame = Render("StartButton", "StartGame");
        Assert.Contains("\"story\"", startGame);
        Assert.Contains("\"endless\"", startGame);

        var options = Render("OptionsManager", "Update");
        Assert.Contains("\"Rumble\"", options);
        Assert.Contains("rumble.isOn ? 1 : 0", options);

        var uiSettings = Render("UiSettings", "UpdateState");
        Assert.Contains("\"UiSize\"", uiSettings);
        Assert.Contains("sAuto.isOn", uiSettings);
        Assert.Contains("sSmall.isOn", uiSettings);

        var notebookCount = Render("GameControllerScript", "UpdateNotebookCount");
        Assert.Contains("\"/7 Notebooks\"", notebookCount);
        Assert.Contains("\" Notebooks\"", notebookCount);

        var gcUpdate = Render("GameControllerScript", "Update");
        Assert.Contains("warning", gcUpdate);
        Assert.Contains("SetActive(", gcUpdate);

        var mathUpdate = Render("MathGameScript", "Update");
        Assert.Contains("SetBool(\"talking\"", mathUpdate);

        foreach (var (type, method) in new[]
        {
            ("AgentTest", "FixedUpdate"),
            ("PlaytimeScript", "FixedUpdate"),
            ("PrincipalScript", "FixedUpdate"),
        })
        {
            var code = Render(type, method);
            Assert.Contains("coolDown <= 0f", code);
            Assert.DoesNotContain("default(int)", code);
        }
    }

    [Fact]
    public void StackStructs_And_VectorBranches_And_InputBinding_RecoverCleanly()
    {
        var pickup = Render("PickupScript", "Update");
        Assert.Contains("hitInfo.transform", pickup);
        Assert.DoesNotContain("RaycastHit*", pickup);

        var move = Render("PlayerScript", "PlayerMove");
        Assert.Contains("transform.forward", move);
        Assert.Contains("!hugging", move);
        Assert.DoesNotContain("NativeIntrinsics", move);

        var inputLoad = Render("InputManager", "Load");
        Assert.Contains("TryParse", inputLoad);
        Assert.Contains("GetDefaultBinding", inputLoad);
        Assert.Contains("(KeyCode)", inputLoad);

        var inputUpdate = Render("InputManager", "Update");
        Assert.DoesNotContain("NativeIntrinsics", inputUpdate);

        var controlsUpdate = Render("ControlsMenu", "UpdateAllButtonTexts");
        Assert.DoesNotContain("NativeIntrinsics", controlsUpdate);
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

    [Fact]
    public void QuaternionMultiply_BootAnimationCoroutine_And_InputModify_RecoverCleanly()
    {
        var cam = Render("CameraScript", "LateUpdate");
        Assert.Contains("rotation = rotation2 * quaternion;", cam);
        Assert.Contains("transform6.rotation = rotation;", cam);
        Assert.DoesNotMatch(@"return;\s*transform6\.rotation\s*=\s*rotation;", cam);

        var camSimple = Render("CameraScript_Simple", "LateUpdate");
        Assert.Contains("rotation * Quaternion.Euler(", camSimple);
        Assert.DoesNotContain("default(Quaternion)", camSimple);

        var useItem = Render("GameControllerScript", "UseItem");
        Assert.Contains("ActivateBoots();", useItem);
        Assert.Contains("StartCoroutine(BootAnimation());", useItem);
        Assert.Contains("StartCoroutine(Teleporter());", useItem);

        var modify = Render("InputManager", "Modify");
        Assert.Contains("value.primaryKey", modify);
        Assert.Contains("value.secondaryKey", modify);
        Assert.DoesNotContain("NativeIntrinsics", modify);
    }

    [Fact]
    public void GlobalReadabilityPasses_CleanWin32NullGuardsAndVectorOps()
    {
        var platformStart = Render("PlatformSpecificMenu", "Start");
        Assert.Contains("pC.SetActive(value: true);", platformStart);
        Assert.DoesNotContain("throw null", platformStart);
        Assert.DoesNotContain("(object)", platformStart);

        var backClose = Render("BackButtonScript", "CloseScreen");
        Assert.Contains("screen.SetActive(value: false);", backClose);
        Assert.DoesNotContain("throw null", backClose);
        Assert.DoesNotContain("(object)", backClose);

        var underline = Render("TextUnderliner", "Underline");
        Assert.Contains("text.fontStyle = FontStyles.Underline;", underline);
        Assert.DoesNotContain("throw null", underline);
        Assert.DoesNotContain("(object)", underline);

        var bullyStay = Render("BullyScript", "OnTriggerStay");
        Assert.Contains("other.transform.name == \"Principal of the Thing\"", bullyStay);
        Assert.DoesNotContain("throw null", bullyStay);
        Assert.DoesNotContain("(object)", bullyStay);

        var quarterStart = Render("QuarterSpawnScript", "Start");
        Assert.Contains("transform.position = Vector3.up * 4f + location.position;", quarterStart);
    }

    [Fact]
    public void Win32_InlinedCallReconstructor_OutlinesHelpersWithoutSelfRecursion()
    {
        var principal = Render("PrincipalScript");
        Assert.Contains("TargetPlayer();", principal);
        Assert.Contains("TargetBully();", principal);
        Assert.Contains("Wander();", principal);
        Assert.Contains("officeDoor.LockDoor(lockTime[detentions]);", principal);

        var craftersTrigger = Render("CraftersTriggerScript");
        Assert.Contains("crafters.GiveLocation(goTarget.position, false);", craftersTrigger);
        Assert.Contains("crafters.GiveLocation(fleeTarget.position, true);", craftersTrigger);

        var door = Render("DoorScript");
        Assert.Contains("OpenDoor();", door);

        var alarmClock = Render("AlarmClockScript", "Update");
        Assert.Contains("Alarm();", alarmClock);

        var facultyTrigger = Render("FacultyTriggerScript", "OnTriggerStay");
        Assert.Contains("ps.ResetGuilt(\"faculty\", 1f);", facultyTrigger);

        var bullyStay = Render("BullyScript", "OnTriggerStay");
        Assert.Contains("Reset();", bullyStay);
        Assert.DoesNotContain("OnTriggerStay(other);", bullyStay);

        var audioQueue = Render("AudioQueueScript");
        Assert.Contains("PlayQueue();", audioQueue);
        Assert.Contains("UnqueueAudio();", audioQueue);

        var gcUseItem = Render("GameControllerScript", "UseItem");
        Assert.Contains("Disappoint();", gcUseItem);
        Assert.Contains("SilenceDoor();", gcUseItem);
        Assert.Contains("GoCrazy();", gcUseItem);
    }
}
