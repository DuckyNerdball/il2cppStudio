using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// SDK discovery for the compile gate: with DOTNET_ROOT unset and no SDK beside
/// the running process (the self-contained publish shape), a dotnet found on
/// PATH through a symlink must still lead to the install root holding the SDK
/// layout, because the layout sits beside the link target, not beside the link.
/// </summary>
public sealed class CompileGateSdkDiscoveryTests
{
    [Fact]
    public void SymlinkedDotnetOnPathResolvesToInstallRoot()
    {
        var exe = OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet";
        var temp = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"sdk-discovery-{Guid.NewGuid():N}"));
        try
        {
            // Fake install layout: host executable, SDK compiler, targeting pack.
            var installRoot = Path.Combine(temp.FullName, "install");
            var csc = Path.Combine(installRoot, "sdk", "9.0.100", "Roslyn", "bincore", "csc.dll");
            var refDir = Path.Combine(installRoot, "packs", "Microsoft.NETCore.App.Ref",
                "9.0.0", "ref", "net9.0");
            Directory.CreateDirectory(Path.GetDirectoryName(csc)!);
            Directory.CreateDirectory(refDir);
            File.WriteAllBytes(Path.Combine(installRoot, exe), []);
            File.WriteAllBytes(csc, []);
            foreach (var name in new[]
                     {
                         "System.Runtime.dll", "System.Console.dll",
                         "System.Runtime.InteropServices.dll", "netstandard.dll",
                     })
                File.WriteAllBytes(Path.Combine(refDir, name), []);

            // PATH carries only a link, chained through a second relative link,
            // so the final target resolution is what is exercised.
            var linkDir = Directory.CreateDirectory(Path.Combine(temp.FullName, "links"));
            var binDir = Directory.CreateDirectory(Path.Combine(temp.FullName, "bin"));
            TryCreateSymbolicLinkOrSkip(
                Path.Combine(linkDir.FullName, exe), Path.Combine(installRoot, exe));
            TryCreateSymbolicLinkOrSkip(
                Path.Combine(binDir.FullName, exe),
                Path.Combine("..", "links", exe));

            var roots = CompileGate
                .DotnetRoots(null, null, null, binDir.FullName)
                .ToList();
            Assert.Equal([installRoot], roots);

            var compiler = CompileGate.FindCompiler(roots);
            Assert.NotNull(compiler);
            Assert.Equal(Path.Combine(installRoot, exe), compiler.Dotnet);
            Assert.Equal(csc, compiler.CscDll);
            Assert.Equal(4, compiler.References.Count);
            Assert.All(compiler.References,
                reference => Assert.StartsWith(installRoot, reference, StringComparison.Ordinal));
        }
        finally
        {
            temp.Delete(recursive: true);
        }
    }

    [Fact]
    public void ExplicitCandidatesKeepPriorityOverPath()
    {
        var exe = OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet";
        var temp = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"sdk-discovery-{Guid.NewGuid():N}"));
        try
        {
            var binDir = Directory.CreateDirectory(Path.Combine(temp.FullName, "bin"));
            File.WriteAllBytes(Path.Combine(binDir.FullName, exe), []);

            var explicitRoot = Path.Combine(temp.FullName, "explicit");
            var processDir = Path.Combine(temp.FullName, "process");
            var runtimeRoot = Path.Combine(temp.FullName, "runtime");
            var runtimeDirectory = Path.Combine(runtimeRoot, "shared",
                "Microsoft.NETCore.App", "9.0.0") + Path.DirectorySeparatorChar;

            var roots = CompileGate.DotnetRoots(
                    explicitRoot,
                    Path.Combine(processDir, "app"),
                    runtimeDirectory,
                    binDir.FullName)
                .ToList();
            Assert.Equal([explicitRoot, processDir, runtimeRoot, binDir.FullName], roots);
        }
        finally
        {
            temp.Delete(recursive: true);
        }
    }

    [Fact]
    public void DirectDotnetOnPathResolvesToInstallRoot()
    {
        var exe = OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet";
        var temp = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"sdk-discovery-{Guid.NewGuid():N}"));
        try
        {
            var installRoot = Path.Combine(temp.FullName, "install");
            var csc = Path.Combine(installRoot, "sdk", "9.0.100", "Roslyn", "bincore", "csc.dll");
            var refDir = Path.Combine(installRoot, "packs", "Microsoft.NETCore.App.Ref",
                "9.0.0", "ref", "net9.0");
            Directory.CreateDirectory(Path.GetDirectoryName(csc)!);
            Directory.CreateDirectory(refDir);
            File.WriteAllBytes(Path.Combine(installRoot, exe), []);
            File.WriteAllBytes(csc, []);
            foreach (var name in new[]
                     {
                         "System.Runtime.dll", "System.Console.dll",
                         "System.Runtime.InteropServices.dll", "netstandard.dll",
                     })
                File.WriteAllBytes(Path.Combine(refDir, name), []);

            var roots = CompileGate.DotnetRoots(null, null, null, installRoot).ToList();
            Assert.Equal([installRoot], roots);

            var compiler = CompileGate.FindCompiler(roots);
            Assert.NotNull(compiler);
            Assert.Equal(Path.Combine(installRoot, exe), compiler.Dotnet);
            Assert.Equal(csc, compiler.CscDll);
            Assert.Equal(4, compiler.References.Count);
        }
        finally
        {
            temp.Delete(recursive: true);
        }
    }

    private static void TryCreateSymbolicLinkOrSkip(string path, string pathToTarget)
    {
        try
        {
            File.CreateSymbolicLink(path, pathToTarget);
        }
        catch (Exception ex) when (OperatingSystem.IsWindows()
            && (ex is UnauthorizedAccessException
                || ex is IOException { HResult: unchecked((int)0x80070522) }))
        {
            Assert.Skip("Creating symlinks requires elevated privileges or Developer Mode on Windows.");
        }
    }
}
