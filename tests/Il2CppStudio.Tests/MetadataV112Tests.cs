using System.IO.Compression;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Unit and fixture-guarded integration tests for Metadata v112 (Unity 6000.7 / 7000.0),
/// Unity 7000 Android lib/* metadata/resource layout, Unity 7000+ Il2CppClass vtable offset,
/// and Unity 5.5 Brotli WebGL bundles.
/// </summary>
public sealed class MetadataV112Tests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    private static string RequireTarget(string relativeUnderTemplate)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine(root, "testdata", "template", relativeUnderTemplate);
        if (path is null || (!Directory.Exists(path) && !File.Exists(path)))
            Assert.Skip($"Test fixture 'testdata/template/{relativeUnderTemplate}' not found.");
        return path!;
    }

    [Fact]
    public void ApkExtractor_LoadsUnity7000LibMetadataAndResourcesSo()
    {
        var tempApk = Path.Combine(Path.GetTempPath(), $"il2cpp-u7k-apk-{Guid.NewGuid():N}.apk");
        try
        {
            byte[] fakeMeta = [0xAF, 0x1B, 0xB1, 0xFA, 0x70, 0x00, 0x00, 0x00];
            byte[] fakeRes = [0x01, 0x02, 0x03, 0x04];

            using (var fs = new FileStream(tempApk, FileMode.Create, FileAccess.ReadWrite))
            using (var zip = new ZipArchive(fs, ZipArchiveMode.Create))
            {
                var metaEntry = zip.CreateEntry("lib/arm64-v8a/libil2cpp-global-metadata.dat.so", CompressionLevel.NoCompression);
                using (var ms = metaEntry.Open()) ms.Write(fakeMeta);

                var resEntry = zip.CreateEntry("lib/arm64-v8a/libil2cpp-Test.dll-resources.dat.so", CompressionLevel.NoCompression);
                using (var rs = resEntry.Open()) rs.Write(fakeRes);
            }

            var sink = Sink();
            using var session = ApkExtractor.OpenZeroCopy(tempApk, null, null, sink);
            Assert.NotNull(session);
            Assert.NotNull(session!.Metadata);
            Assert.Equal("lib/arm64-v8a/libil2cpp-global-metadata.dat.so", Path.GetFileName(session.MetadataVirtualPath) is var _ ? session.MetadataVirtualPath!.Split("::")[1] : null);
            Assert.Equal(fakeMeta, session.Metadata!.ToByteArray());
            Assert.True(session.DataFiles.ContainsKey("Test.dll-resources.dat"));
            Assert.Equal(fakeRes, session.DataFiles["Test.dll-resources.dat"].ToByteArray());
        }
        finally
        {
            if (File.Exists(tempApk)) File.Delete(tempApk);
        }
    }

    [Fact]
    public void WebDataExtractor_RecognizesUnity55BrotliExtensions()
    {
        Assert.True(WebDataExtractor.IsDataFilePath("brotli.databr"));
        Assert.True(WebDataExtractor.IsLegacyAsmJsPath("brotli.asm.jsbr"));
        Assert.True(WebDataExtractor.IsLegacyAsmJsPath("brotli.membr"));
        Assert.True(WebDataExtractor.IsLegacyAsmJsPath("brotli.jsbr"));
    }

    [Fact]
    public void NativeSymbolizer_DetectsUnity7000TypeObjectField()
    {
        Assert.True(NativeSymbolizer.IsUnity7000OrNewer("7000.0.0a23"));
        Assert.True(NativeSymbolizer.IsUnity7000OrNewer("7001.2.3f1"));
        Assert.False(NativeSymbolizer.IsUnity7000OrNewer("6000.7.0f1"));
        Assert.False(NativeSymbolizer.IsUnity7000OrNewer("6000.6.12f1"));
        Assert.False(NativeSymbolizer.IsUnity7000OrNewer(null));
        Assert.False(NativeSymbolizer.IsUnity7000OrNewer(""));
    }

    [Theory]
    [InlineData("6000700f1\\windows\\64")]
    [InlineData("6000700f1\\android\\arm64Release.apk")]
    [InlineData("6000700f1\\linux\\64")]
    [InlineData("6000700f1\\webgl\\brotli\\webasm")]
    public void Unity6000_7_V112_LoadsAndDecompilesCleanly(string relativeTarget)
    {
        var path = RequireTarget(relativeTarget);
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(path, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Equal(new MetadataVersion(112), ws.Metadata.Version);
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        Assert.Empty(sink.Query(DiagnosticSeverity.Warning, DiagnosticCategory.MetadataIntegrity));
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete, "Registration should be complete for Unity 6000.7 v112.");

        // Verify reconstructed tokens and generated method side-table patching (e.g. IActivationFactory).
        var activationFactory = ws.Metadata.TypeDefinitions
            .FirstOrDefault(t => ws.Metadata.GetString(t.NameIndex) == "IActivationFactory");
        if (activationFactory.MethodCount > 0)
            Assert.True(activationFactory.MethodStart >= 0);

        Assert.Contains(ws.Metadata.Methods, m => m.ParameterCount > 0 && ws.Metadata.Parameters[m.ParameterStart].TypeIndex >= 0);
        Assert.All(ws.Metadata.TypeDefinitions.Take(32), td => Assert.NotEqual(0u, td.Token));

        var gcType = Assert.Single(ws.FindTypes("GameControllerScript"));
        var gcCode = ws.Render(gcType, null, CodeView.CSharp);
        Assert.Contains("class GameControllerScript", gcCode, StringComparison.Ordinal);
        Assert.Contains("UpdateItemName", gcCode, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("700000a23\\windows\\64")]
    [InlineData("700000a23\\android\\arm64Release.apk")]
    [InlineData("700000a23\\android\\armv7Release.apk")]
    [InlineData("700000a23\\webgl\\brotli\\webasm")]
    public void Unity7000_V112_WindowsAndAndroidApk_LoadsAndResolvesVTable(string relativeTarget)
    {
        var path = RequireTarget(relativeTarget);
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(path, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Equal(new MetadataVersion(112), ws.Metadata.Version);
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        Assert.Empty(sink.Query(DiagnosticSeverity.Warning, DiagnosticCategory.MetadataIntegrity));
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete, "Registration should be complete for Unity 7000.0 v112.");

        if (relativeTarget.EndsWith("windows\\64", StringComparison.Ordinal))
        {
            var bullyType = Assert.Single(ws.FindTypes("BullyScript"));
            var bullyCode = ws.Render(bullyType, null, CodeView.CSharp);
            Assert.Contains("gc.LoseItem", bullyCode, StringComparison.Ordinal);
            Assert.DoesNotContain("vtable[66]", bullyCode, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void Unity556_WebGlBrotli_LoadsDatabrAndAsmJsbr()
    {
        var path = RequireTarget("556f1\\webgl\\brotli");
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(path, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.Contains(ws.Model.Assemblies, a => a.Name == "Assembly-CSharp-firstpass");
    }

    [Fact]
    public void Unity6000_7_Win64_CrtMathAndCoroutines_MatchGroundTruth()
    {
        var path = RequireTarget("6000700f1\\windows\\64");
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(path, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var spinCs = ws.Render(Assert.Single(ws.FindTypes("ObjectSpin")), null, CodeView.CSharp);
        Assert.Contains("Math.Cos", spinCs, StringComparison.Ordinal);
        Assert.Contains("Math.Sin", spinCs, StringComparison.Ordinal);
        Assert.Contains("Math.Round", spinCs, StringComparison.Ordinal);
        Assert.DoesNotContain("CallNative", spinCs, StringComparison.Ordinal);

        var ctrlCs = ws.Render(Assert.Single(ws.FindTypes("ControlsMenu")), null, CodeView.CSharp);
        Assert.Contains("IEnumerator RebindCoroutine(", ctrlCs, StringComparison.Ordinal);
        Assert.DoesNotContain("_RebindCoroutine_d__", ctrlCs, StringComparison.Ordinal);
    }

    [Fact]
    public void Unity6000_7_WinArm64_And_AndroidArm64_RecoverVectorAndRoundingHelpers()
    {
        var winArmPath = RequireTarget("6000700f1\\windows\\arm");
        var sink1 = Sink();
        using (var wsArm = Il2CppWorkspace.Load(winArmPath, sink1, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true }))
        {
            WorkspaceSetup.Attach(wsArm);
            var aiCs = wsArm.Render(Assert.Single(wsArm.FindTypes("AILocationSelectorScript")), null, CodeView.CSharp);
            Assert.Contains("Mathf.RoundToInt(Random.Range(", aiCs, StringComparison.Ordinal);
        }

        var apkPath = RequireTarget("6000700f1\\android\\arm64Release.apk");
        var sink2 = Sink();
        using var wsApk = Il2CppWorkspace.Load(apkPath, sink2, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(wsApk);

        var pickupCs = wsApk.Render(Assert.Single(wsApk.FindTypes("PickupScript")), null, CodeView.CSharp);
        Assert.Contains("Vector3.Distance(", pickupCs, StringComparison.Ordinal);

        var gcCs = wsApk.Render(Assert.Single(wsApk.FindTypes("GameControllerScript")), null, CodeView.CSharp);
        Assert.Contains("IEnumerator BootAnimation(", gcCs, StringComparison.Ordinal);
        Assert.DoesNotContain("_BootAnimation_d__", gcCs, StringComparison.Ordinal);
    }
}
