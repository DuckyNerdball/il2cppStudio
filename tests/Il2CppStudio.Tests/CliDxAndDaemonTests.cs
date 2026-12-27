using System.Text;
using Il2CppStudio.Cli;
using Il2CppStudio.Cli.Daemon;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

[Collection(EnvironmentSwitchCollection.Name)]
public sealed class CliDxAndDaemonTests
{
    private static string TempDir(string prefix = "il2cpp-dx-")
    {
        var dir = Path.Combine(Path.GetTempPath(), prefix + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    [Fact]
    public void CliStyle_DetectsTtyNoColorCiTermDumbAndJson()
    {
        Assert.True(CliStyle.IsEnabled(isOutputRedirected: false, jsonMode: false, noColor: null, ci: null, term: "xterm-256color"));
        Assert.False(CliStyle.IsEnabled(isOutputRedirected: true, jsonMode: false, noColor: null, ci: null, term: "xterm-256color"));
        Assert.False(CliStyle.IsEnabled(isOutputRedirected: false, jsonMode: true, noColor: null, ci: null, term: "xterm-256color"));
        Assert.False(CliStyle.IsEnabled(isOutputRedirected: false, jsonMode: false, noColor: "1", ci: null, term: "xterm-256color"));
        Assert.False(CliStyle.IsEnabled(isOutputRedirected: false, jsonMode: false, noColor: null, ci: "true", term: "xterm-256color"));
        Assert.False(CliStyle.IsEnabled(isOutputRedirected: false, jsonMode: false, noColor: null, ci: null, term: "dumb"));

        var plainTable = CliStyle.FormatTable(["Bucket", "Size"], [["reg-cache", "12 KB"], ["apk", "3 MB"]], styled: false);
        Assert.DoesNotContain("\x1b[", plainTable);
        Assert.Contains("reg-cache", plainTable);
        Assert.Contains("12 KB", plainTable);

        var styledTable = CliStyle.FormatTable(["Bucket", "Size"], [["reg-cache", "12 KB"]], styled: true);
        Assert.Contains("\x1b[", styledTable);
        Assert.Contains("reg-cache", styledTable);
        Assert.Contains("12 KB", styledTable);
        Assert.Equal("512 B", CliStyle.FormatBytes(512));
        Assert.Equal("2.0 KB", CliStyle.FormatBytes(2048));
        Assert.Equal("1.50 MB", CliStyle.FormatBytes(1024 * 1024 + 512 * 1024));
    }

    [Fact]
    public void CacheManager_InspectsBucketsClearsSafelyAndRefusesSymlinks()
    {
        var root = TempDir("il2cpp-cache-");
        var outside = TempDir("il2cpp-outside-");
        try
        {
            var decDir = Path.Combine(root, "decompile-cache");
            var regDir = Path.Combine(root, "reg-cache");
            var apkDir = Path.Combine(root, "apk");
            Directory.CreateDirectory(decDir);
            Directory.CreateDirectory(regDir);
            Directory.CreateDirectory(apkDir);
            File.WriteAllBytes(Path.Combine(decDir, "a.dcache"), new byte[120]);
            File.WriteAllBytes(Path.Combine(decDir, "b.dcache"), new byte[80]);
            File.WriteAllBytes(Path.Combine(regDir, "r.bin"), new byte[50]);
            File.WriteAllBytes(Path.Combine(apkDir, "lib.so"), new byte[30]);

            var outsideFile = Path.Combine(outside, "keep.txt");
            File.WriteAllText(outsideFile, "do-not-delete");
            var createdSymlink = false;
            if (!OperatingSystem.IsWindows())
            {
                Directory.CreateSymbolicLink(Path.Combine(root, "link-escape"), outside);
                createdSymlink = true;
            }

            var report = CacheManager.Inspect(root);
            Assert.True(report.Exists);
            Assert.Equal(4, report.TotalFiles);
            Assert.Equal(280, report.TotalBytes);
            Assert.Contains(report.Buckets, b => b.Name == "decompile-cache" && b.Files == 2 && b.Bytes == 200);
            Assert.Contains(report.Buckets, b => b.Name == "reg-cache" && b.Files == 1 && b.Bytes == 50);
            Assert.Contains(report.Buckets, b => b.Name == "apk" && b.Files == 1 && b.Bytes == 30);
            if (createdSymlink)
                Assert.Contains(report.Buckets, b => b.Name == "link-escape" && b.IsSymlink && b.Bytes == 0);

            var cleared = CacheManager.Clear(root);
            Assert.Equal(4, cleared.FilesRemoved);
            Assert.Equal(280, cleared.BytesFreed);
            Assert.Equal(3, cleared.DirectoriesRemoved);
            Assert.True(File.Exists(outsideFile));
            if (createdSymlink)
                Assert.Equal(1, cleared.SkippedSymlinks);

            var after = CacheManager.Inspect(root);
            Assert.Equal(0, after.TotalFiles);
            Assert.Equal(0, after.TotalBytes);
        }
        finally
        {
            if (Directory.Exists(root)) Directory.Delete(root, true);
            if (Directory.Exists(outside)) Directory.Delete(outside, true);
        }
    }

    [Fact]
    public void DecompileCache_SupportsIncrementalSubsetMergeErrorFilteringAndNoCache()
    {
        var cacheDir = TempDir("il2cpp-dcache-");
        var prevNoCache = Environment.GetEnvironmentVariable(EnvSwitches.NoCache);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, null);
            var key = DecompileCache.ComputeKey("fp-1", "Assembly-CSharp.dll", false, true, false, "");
            var otherKey = DecompileCache.ComputeKey("fp-2", "Assembly-CSharp.dll", false, true, false, "");
            Assert.NotEqual(key, otherKey);

            var initialTypes = new List<CachedDecompiledType>
            {
                new(2, "TypeTwo", "class TypeTwo {}", ""),
                new(1, "TypeOne", "class TypeOne {}", ""),
            };
            var initialErrors = new List<CachedErrorEntry>
            {
                new(-1, new DecompilationErrorLog.Entry(default, "Warn", "Assembly", null, "asm-warn", null)),
                new(1, new DecompilationErrorLog.Entry(default, "Note", "TypeOne", null, "one-note", null)),
                new(2, new DecompilationErrorLog.Entry(default, "Note", "TypeTwo", null, "two-note", null)),
            };
            DecompileCache.WriteTagged(key, initialTypes, initialErrors, cacheDir);

            // Subset hit + tagged error filtering.
            Assert.True(DecompileCache.TryReadMap(key, out var map1, out var errs1, cacheDir));
            Assert.Equal(2, map1.Count);
            Assert.True(map1.ContainsKey(1));
            Assert.True(map1.ContainsKey(2));
            Assert.Equal(3, errs1.Count);
            Assert.Contains(errs1, e => e.TypeIndex == 1 && e.Entry.Message == "one-note");
            Assert.Contains(errs1, e => e.TypeIndex == -1 && e.Entry.Message == "asm-warn");

            // Merge missing TypeIndex=3 and verify deterministic sorted output.
            DecompileCache.WriteMerged(
                key,
                map1,
                [new CachedDecompiledType(3, "TypeThree", "class TypeThree {}", "")],
                errs1,
                [new CachedErrorEntry(3, new DecompilationErrorLog.Entry(default, "Note", "TypeThree", null, "three-note", null))],
                cacheDir);

            Assert.True(DecompileCache.TryRead(key, out var mergedList, out var mergedErrs, cacheDir));
            Assert.Equal([1, 2, 3], mergedList.Select(e => e.TypeIndex).ToArray());
            Assert.Contains(mergedErrs, e => e.Message == "one-note");
            Assert.Contains(mergedErrs, e => e.Message == "two-note");
            Assert.Contains(mergedErrs, e => e.Message == "three-note");

            // Different fingerprint misses cleanly.
            Assert.False(DecompileCache.TryReadMap(otherKey, out _, out _, cacheDir));

            // IL2CPPSTUDIO_NO_CACHE=1 disables reads and writes.
            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, "1");
            Assert.False(DecompileCache.TryReadMap(key, out _, out _, cacheDir));
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, prevNoCache);
            if (Directory.Exists(cacheDir)) Directory.Delete(cacheDir, true);
        }
    }

    [Fact]
    public void DaemonOptionsIdentity_DistinguishesEveryLoadOptionAndSignatureLibrary()
    {
        var baseline = new WorkspaceOptions();
        var id = DaemonServer.ComputeOptionsIdentity(baseline, "switches-a");
        Assert.NotEqual("", id);
        Assert.Equal(id, DaemonServer.ComputeOptionsIdentity(new WorkspaceOptions(), "switches-a"));
        Assert.NotEqual(id, DaemonServer.ComputeOptionsIdentity(baseline, "switches-b"));
        Assert.NotEqual(id, DaemonServer.ComputeOptionsIdentity(
            baseline with { RelaxInlinedAccess = true }, "switches-a"));
        Assert.NotEqual(id, DaemonServer.ComputeOptionsIdentity(
            baseline with { ArchitectureOverride = CpuArchitecture.Arm64 }, "switches-a"));
        Assert.NotEqual(id, DaemonServer.ComputeOptionsIdentity(
            baseline with { MetadataXorKey = "5A" }, "switches-a"));
        Assert.NotEqual(id, DaemonServer.ComputeOptionsIdentity(
            baseline with { AdditionalApkPaths = ["a.apk", "b.apk"] }, "switches-a"));
        Assert.NotEqual(
            DaemonServer.ComputeOptionsIdentity(
                baseline with { AdditionalApkPaths = ["a.apk", "b.apk"] }, "switches-a"),
            DaemonServer.ComputeOptionsIdentity(
                baseline with { AdditionalApkPaths = ["b.apk", "a.apk"] }, "switches-a"));

        HelperSignatureLibrary Library(string pattern) => new(
            [new HelperSignatureEntry(RuntimeHelperKind.WriteBarrier, "6000.0.58f2", "x64", pattern, "test")]);
        var sigA = DaemonServer.ComputeOptionsIdentity(
            baseline with { HelperSignatures = Library("1:r0;") }, "switches-a");
        Assert.NotEqual(id, sigA);
        Assert.NotEqual(sigA, DaemonServer.ComputeOptionsIdentity(
            baseline with { HelperSignatures = Library("2:r0;") }, "switches-a"));
        Assert.NotEqual(sigA, DaemonServer.ComputeOptionsIdentity(
            baseline with
            {
                HelperSignatures = Library("1:r0;"),
                HelperSignaturesClosestFallback = true,
            }, "switches-a"));
    }

    [Fact]
    public void DaemonOptionsIdentity_PathOptionContentChangeInvalidates()
    {
        var dir = TempDir("il2cpp-daemon-opt-");
        try
        {
            var keyset = Path.Combine(dir, "keys.txt");
            File.WriteAllText(keyset, "aaaa");
            var options = new WorkspaceOptions { SwitchKeysetPath = keyset };
            var before = DaemonServer.ComputeOptionsIdentity(options, "s");
            File.WriteAllText(keyset, "bbbb"); // same length, same path
            Assert.NotEqual(before, DaemonServer.ComputeOptionsIdentity(options, "s"));
        }
        finally
        {
            if (Directory.Exists(dir)) Directory.Delete(dir, true);
        }
    }

    [Fact]
    public void DaemonEndpoint_UnixSocketPathStaysWithinLengthLimit()
    {
        if (OperatingSystem.IsWindows()) return;
        var longRoot = Path.Combine(Path.GetTempPath(), new string('x', 120), "cache");
        var endpoint = DaemonProtocol.EndpointName(longRoot);
        Assert.True(Encoding.UTF8.GetByteCount(endpoint) < 104, endpoint);
        Assert.Equal(endpoint, DaemonProtocol.EndpointName(longRoot));
        Assert.NotEqual(endpoint, DaemonProtocol.EndpointName(longRoot + "-other"));
    }

    [Fact]
    public async Task DaemonServer_IpcRoundTrip_ReusesWarmWorkspaceAndInvalidatesOnContentChange()
    {
        var cacheRoot = TempDir("il2cpp-daemon-");
        using var fixture = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64,
            new Core.Metadata.MetadataVersion(31));
        var prevCacheRoot = Environment.GetEnvironmentVariable(EnvSwitches.CacheRoot);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.CacheRoot, cacheRoot);

            int Invoke(string[] args)
            {
                return CliHost.Run(verbose: false, sink =>
                {
                    using var ws = CliHost.Load(args[1], sink, substituteBcl: true, useBuildBackup: false);
                    Console.WriteLine($"types={ws.Model.Types.Count}");
                    return 0;
                });
            }

            using var server = new DaemonServer(Invoke, idleTimeoutSeconds: 60, cacheRoot: cacheRoot);
            using var cts = new CancellationTokenSource(TimeSpan.FromSeconds(30));
            var serverTask = server.RunAsync(cts.Token);

            // Wait briefly for listener startup.
            DaemonResponse? ping = null;
            for (var i = 0; i < 40; i++)
            {
                ping = await DaemonClient.TrySendAsync(
                    new DaemonRequest(DaemonProtocol.PingCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                    connectTimeoutMs: 150, readTimeoutMs: 2000, cacheRootOverride: cacheRoot, ct: cts.Token);
                if (ping is not null) break;
                await Task.Delay(50, cts.Token);
            }
            Assert.NotNull(ping);
            Assert.Equal("pong", ping!.Stdout);

            // 1st call: cold miss.
            var r1 = await DaemonClient.TrySendAsync(
                new DaemonRequest("info", ["info", fixture.Root], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                connectTimeoutMs: 500, readTimeoutMs: 15000, cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(r1);
            Assert.Equal(0, r1!.ExitCode);
            Assert.False(r1.WorkspaceCacheHit);
            Assert.Contains("types=", r1.Stdout);

            // 2nd call: warm hit!
            var r2 = await DaemonClient.TrySendAsync(
                new DaemonRequest("info", ["info", fixture.Root], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                connectTimeoutMs: 500, readTimeoutMs: 15000, cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(r2);
            Assert.Equal(0, r2!.ExitCode);
            Assert.True(r2.WorkspaceCacheHit);
            Assert.Equal(r1.Stdout, r2.Stdout);

            // A request carrying client switches executes under them and does
            // not reuse the switch-less warm workspace; repeating it hits.
            var switched = new DaemonRequest(
                "info", ["info", fixture.Root], Environment.CurrentDirectory,
                false, false, false, false, cacheRoot,
                new Dictionary<string, string> { [EnvSwitches.NoExactBox] = "1" });
            var rSwitch1 = await DaemonClient.TrySendAsync(
                switched, connectTimeoutMs: 500, readTimeoutMs: 15000,
                cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(rSwitch1);
            Assert.Equal(0, rSwitch1!.ExitCode);
            Assert.False(rSwitch1.WorkspaceCacheHit);
            var rSwitch2 = await DaemonClient.TrySendAsync(
                switched, connectTimeoutMs: 500, readTimeoutMs: 15000,
                cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(rSwitch2);
            Assert.True(rSwitch2!.WorkspaceCacheHit);
            // The daemon process environment is restored between requests.
            Assert.Null(Environment.GetEnvironmentVariable(EnvSwitches.NoExactBox));

            var status = await DaemonClient.TrySendAsync(
                new DaemonRequest(DaemonProtocol.StatusCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                connectTimeoutMs: 500, readTimeoutMs: 5000, cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(status);
            Assert.Equal(4, status!.RequestsServed);

            // Same-length byte mutation in binary must invalidate the warm workspace immediately.
            using (var fs = new FileStream(fixture.BinaryPath, FileMode.Open, FileAccess.ReadWrite, FileShare.ReadWrite | FileShare.Delete))
            {
                fs.Seek(-1, SeekOrigin.End);
                var lastByte = fs.ReadByte();
                fs.Seek(-1, SeekOrigin.End);
                fs.WriteByte((byte)(lastByte ^ 0xFF));
            }

            var r3 = await DaemonClient.TrySendAsync(
                new DaemonRequest("info", ["info", fixture.Root], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                connectTimeoutMs: 500, readTimeoutMs: 15000, cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(r3);
            Assert.False(r3!.WorkspaceCacheHit);

            // Stop cleanly.
            var stop = await DaemonClient.TrySendAsync(
                new DaemonRequest(DaemonProtocol.StopCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                connectTimeoutMs: 500, readTimeoutMs: 5000, cacheRootOverride: cacheRoot, ct: cts.Token);
            Assert.NotNull(stop);
            await serverTask.WaitAsync(TimeSpan.FromSeconds(5));
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.CacheRoot, prevCacheRoot);
            if (Directory.Exists(cacheRoot)) Directory.Delete(cacheRoot, true);
        }
    }

    [Fact]
    public void DaemonProtocol_UnixSocketPath_StaysUnderMacOsLimitForLongCacheRoots()
    {
        var shortPath = DaemonProtocol.ResolveUnixSocketPath("/tmp/c", "alice");
        Assert.Equal("/tmp/c/daemon/daemon.sock", shortPath);
        Assert.True(Encoding.UTF8.GetByteCount(shortPath) <= DaemonProtocol.MaxUnixSocketPathBytes);
        Assert.True(Encoding.UTF8.GetByteCount(shortPath) < 90);

        const string longMacRoot = "/var/folders/24/8k48jl6d249_n_qfxwsl6xvm0000gn/T/il2cpp-daemon-0123456789abcdef0123456789abcdef";
        var longPathA = DaemonProtocol.ResolveUnixSocketPath(longMacRoot, "alice");
        var longPathASame = DaemonProtocol.ResolveUnixSocketPath(longMacRoot, "alice");
        var longPathOtherUser = DaemonProtocol.ResolveUnixSocketPath(longMacRoot, "bob");
        var longPathOtherRoot = DaemonProtocol.ResolveUnixSocketPath(longMacRoot + "-2", "alice");

        Assert.StartsWith("/tmp/il2cpp-", longPathA, StringComparison.Ordinal);
        Assert.EndsWith("/d.sock", longPathA, StringComparison.Ordinal);
        Assert.True(Encoding.UTF8.GetByteCount(longPathA) < 90);
        Assert.True(Encoding.UTF8.GetByteCount(longPathA) < 100);
        Assert.Equal(longPathA, longPathASame);
        Assert.NotEqual(longPathA, longPathOtherUser);
        Assert.NotEqual(longPathA, longPathOtherRoot);

        var utf8LongRoot = "/var/folders/" + new string('é', 60);
        Assert.True(Encoding.UTF8.GetByteCount(utf8LongRoot) > 100);
        var utf8Path = DaemonProtocol.ResolveUnixSocketPath(utf8LongRoot, "alice");
        Assert.StartsWith("/tmp/il2cpp-", utf8Path, StringComparison.Ordinal);
        Assert.EndsWith("/d.sock", utf8Path, StringComparison.Ordinal);
        Assert.True(Encoding.UTF8.GetByteCount(utf8Path) < 90);
        Assert.True(Encoding.UTF8.GetByteCount(utf8Path) < 100);
    }
}
