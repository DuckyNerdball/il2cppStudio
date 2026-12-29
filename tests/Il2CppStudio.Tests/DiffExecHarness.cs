using System.Diagnostics;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>Outcome of executing one method invocation inside a collectible load context.</summary>
public sealed record ExecutionOutcome(object? ReturnValue, object?[] PostArgs, Type? ExceptionType);

/// <summary>Summary returned by <see cref="DiffExecHarness.CompareMethods"/>.</summary>
public sealed record DiffExecResult(int Tested, int Matched, string? FirstMismatch)
{
    public bool AllMatched => Tested > 0 && Matched == Tested && FirstMismatch is null;
}

/// <summary>
/// Clean-room differential execution oracle for behavioral verification of lifted and
/// decompiled C# methods in isolated collectible <see cref="AssemblyLoadContext"/>s.
/// </summary>
public static class DiffExecHarness
{
    public static readonly int[] BoundaryInt32 =
    [
        int.MinValue, int.MinValue + 1, -1_000_000, -1001, -1000, -101, -100, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1,
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 99, 100, 101, 999, 1000, 1001, 1_000_000, int.MaxValue - 1, int.MaxValue,
    ];

    public static readonly uint[] BoundaryUInt32 =
    [
        0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 99u, 100u, 101u, 999u, 1000u, 1001u,
        0x7FFFFFFFu, 0x80000000u, 0x80000001u, uint.MaxValue - 1u, uint.MaxValue,
    ];

    public static readonly long[] BoundaryInt64 =
    [
        long.MinValue, long.MinValue + 1L, -(1L << 40), int.MinValue - 1L, int.MinValue, -100L, -10L, -7L, -3L, -1L,
        0L, 1L, 3L, 7L, 10L, 100L, int.MaxValue, int.MaxValue + 1L, 1L << 40, long.MaxValue - 1L, long.MaxValue,
    ];

    public static readonly ulong[] BoundaryUInt64 =
    [
        0UL, 1UL, 2UL, 3UL, 7UL, 10UL, 100UL, 1000UL, 0xFFFFFFFFUL, 1UL << 40,
        (ulong)long.MaxValue, 0x8000000000000000UL, ulong.MaxValue - 1UL, ulong.MaxValue,
    ];

    public static readonly float[] BoundarySingle =
    [
        float.NegativeInfinity, float.MinValue, -100.5f, -1f, -0.0f, 0.0f, 1f, 100.5f, float.MaxValue,
        float.Epsilon, float.PositiveInfinity, float.NaN,
    ];

    public static readonly double[] BoundaryDouble =
    [
        double.NegativeInfinity, double.MinValue, -100.5, -1.0, -0.0, 0.0, 1.0, 100.5, double.MaxValue,
        double.Epsilon, double.PositiveInfinity, double.NaN,
    ];

    public static List<int> Int32Vectors(int randomCount = 64, int seed = 0x112C99)
    {
        var list = new List<int>(BoundaryInt32);
        var rng = new Random(seed);
        for (var i = 0; i < randomCount; i++)
            list.Add(rng.Next(int.MinValue, int.MaxValue));
        return list;
    }

    public static List<uint> UInt32Vectors(int randomCount = 64, int seed = 0x112C99)
    {
        var list = new List<uint>(BoundaryUInt32);
        var rng = new Random(seed);
        for (var i = 0; i < randomCount; i++)
            list.Add(unchecked((uint)rng.Next(int.MinValue, int.MaxValue)));
        return list;
    }

    public static List<long> Int64Vectors(int randomCount = 64, int seed = 0x112C99)
    {
        var list = new List<long>(BoundaryInt64);
        var rng = new Random(seed);
        for (var i = 0; i < randomCount; i++)
            list.Add(rng.NextInt64(long.MinValue, long.MaxValue));
        return list;
    }

    public static List<ulong> UInt64Vectors(int randomCount = 64, int seed = 0x112C99)
    {
        var list = new List<ulong>(BoundaryUInt64);
        var rng = new Random(seed);
        for (var i = 0; i < randomCount; i++)
            list.Add(unchecked((ulong)rng.NextInt64(long.MinValue, long.MaxValue)));
        return list;
    }

    public static byte[] EmitModuleBytes(ModuleDefinition module)
    {
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }

    public static string DecompileModuleToCSharp(byte[] ilBytes, string tempPrefix = "diffexec")
    {
        var tempDir = Path.Combine(Path.GetTempPath(), $"{tempPrefix}_{Guid.NewGuid():N}");
        Directory.CreateDirectory(tempDir);
        var dllPath = Path.Combine(tempDir, "Candidate.dll");
        try
        {
            File.WriteAllBytes(dllPath, ilBytes);
            using var pe = new PEFile(dllPath);
            var resolver = new UniversalAssemblyResolver(dllPath, false, ".NETCoreApp,Version=v11.0");
            var settings = new DecompilerSettings(LanguageVersion.CSharp12_0)
            {
                ThrowOnAssemblyResolveErrors = false,
                FileScopedNamespaces = false,
            };
            var decompiler = new CSharpDecompiler(pe, resolver, settings);
            return decompiler.DecompileWholeModuleAsString();
        }
        finally
        {
            try { Directory.Delete(tempDir, recursive: true); } catch { }
        }
    }

    public static byte[] CompileCSharp(string source, string assemblyName, IReadOnlyList<string>? extraReferences = null)
    {
        var compiler = CompileGate.FindCompiler(CompileGate.DotnetRoots(
            Environment.GetEnvironmentVariable("DOTNET_ROOT"),
            Environment.ProcessPath,
            RuntimeEnvironment.GetRuntimeDirectory(),
            Environment.GetEnvironmentVariable("PATH")))
            ?? throw new InvalidOperationException("No .NET SDK csc.dll compiler found for DiffExec.");

        var tempDir = Path.Combine(Path.GetTempPath(), $"diffexec_csc_{Guid.NewGuid():N}");
        Directory.CreateDirectory(tempDir);
        try
        {
            var srcPath = Path.Combine(tempDir, $"{assemblyName}.cs");
            var outPath = Path.Combine(tempDir, $"{assemblyName}.dll");
            File.WriteAllText(srcPath, source);

            var refPackDir = Path.GetDirectoryName(compiler.References[0])!;
            var args = new List<string>
            {
                compiler.CscDll,
                "-nologo",
                "-target:library",
                "-langversion:latest",
                "-unsafe+",
                "-optimize-",
                $"-out:{outPath}",
                srcPath,
            };
            foreach (var dll in Directory.EnumerateFiles(refPackDir, "*.dll"))
                args.Add($"-r:{dll}");
            if (extraReferences is not null)
                foreach (var extra in extraReferences)
                    args.Add($"-r:{extra}");

            var psi = new ProcessStartInfo(compiler.Dotnet)
            {
                RedirectStandardOutput = true,
                RedirectStandardError = true,
                UseShellExecute = false,
                CreateNoWindow = true,
            };
            foreach (var a in args) psi.ArgumentList.Add(a);

            using var proc = Process.Start(psi)
                ?? throw new InvalidOperationException("Failed to launch csc.dll.");
            var stdout = proc.StandardOutput.ReadToEnd();
            var stderr = proc.StandardError.ReadToEnd();
            proc.WaitForExit();
            if (proc.ExitCode != 0)
                throw new InvalidOperationException($"DiffExec csc.dll failed (exit {proc.ExitCode}):\n{stdout}\n{stderr}\n--- SOURCE ---\n{source}");

            return File.ReadAllBytes(outPath);
        }
        finally
        {
            try { Directory.Delete(tempDir, recursive: true); } catch { }
        }
    }

    public static DiffExecResult CompareMethods(
        byte[] expectedDll,
        byte[] actualDll,
        string typeName,
        string methodName,
        IEnumerable<object?[]> inputs)
    {
        var alcA = new CollectibleAlc("DiffExecExpected");
        var alcB = new CollectibleAlc("DiffExecActual");
        try
        {
            using var msA = new MemoryStream(expectedDll);
            using var msB = new MemoryStream(actualDll);
            var asmA = alcA.LoadFromStream(msA);
            var asmB = alcB.LoadFromStream(msB);

            var tA = asmA.GetType(typeName, throwOnError: true)!;
            var tB = asmB.GetType(typeName, throwOnError: true)!;
            var mA = tA.GetMethod(methodName, BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static)
                ?? throw new MissingMethodException(typeName, methodName);
            var mB = tB.GetMethod(methodName, BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static)
                ?? throw new MissingMethodException(typeName, methodName);

            var tested = 0;
            var matched = 0;
            string? firstMismatch = null;

            foreach (var rawArgs in inputs)
            {
                tested++;
                var outA = InvokeIsolated(mA, CloneArgs(rawArgs));
                var outB = InvokeIsolated(mB, CloneArgs(rawArgs));
                if (OutcomesEqual(outA, outB, out var reason))
                {
                    matched++;
                }
                else
                {
                    firstMismatch ??= $"[{typeName}.{methodName}({FormatArgs(rawArgs)})] {reason} (expected={FormatOutcome(outA)}, actual={FormatOutcome(outB)})";
                }
            }
            return new DiffExecResult(tested, matched, firstMismatch);
        }
        finally
        {
            alcA.Unload();
            alcB.Unload();
        }
    }

    private static ExecutionOutcome InvokeIsolated(MethodInfo method, object?[] args)
    {
        try
        {
            var ret = method.Invoke(null, args);
            return new ExecutionOutcome(ret, args, null);
        }
        catch (TargetInvocationException tie) when (tie.InnerException is not null)
        {
            return new ExecutionOutcome(null, args, tie.InnerException.GetType());
        }
    }

    private static object?[] CloneArgs(object?[] args)
    {
        var copy = new object?[args.Length];
        for (var i = 0; i < args.Length; i++)
            copy[i] = args[i] is Array arr ? arr.Clone() : args[i];
        return copy;
    }

    private static bool OutcomesEqual(ExecutionOutcome a, ExecutionOutcome b, out string reason)
    {
        if (a.ExceptionType != b.ExceptionType)
        {
            reason = $"exception mismatch: {a.ExceptionType?.Name ?? "none"} vs {b.ExceptionType?.Name ?? "none"}";
            return false;
        }
        if (a.ExceptionType is not null)
        {
            reason = "";
            return true;
        }
        if (!ValuesEqual(a.ReturnValue, b.ReturnValue))
        {
            reason = $"return mismatch: {FormatVal(a.ReturnValue)} vs {FormatVal(b.ReturnValue)}";
            return false;
        }
        if (a.PostArgs.Length != b.PostArgs.Length)
        {
            reason = "arg count mismatch";
            return false;
        }
        for (var i = 0; i < a.PostArgs.Length; i++)
        {
            if (!ValuesEqual(a.PostArgs[i], b.PostArgs[i]))
            {
                reason = $"out/ref arg[{i}] mismatch: {FormatVal(a.PostArgs[i])} vs {FormatVal(b.PostArgs[i])}";
                return false;
            }
        }
        reason = "";
        return true;
    }

    public static bool ValuesEqual(object? a, object? b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is null || b is null) return false;
        if (a is float fa && b is float fb)
            return (float.IsNaN(fa) && float.IsNaN(fb))
                || BitConverter.SingleToInt32Bits(fa) == BitConverter.SingleToInt32Bits(fb);
        if (a is double da && b is double db)
            return (double.IsNaN(da) && double.IsNaN(db))
                || BitConverter.DoubleToInt64Bits(da) == BitConverter.DoubleToInt64Bits(db);
        if (a is Array arrA && b is Array arrB)
        {
            if (arrA.Length != arrB.Length) return false;
            for (var i = 0; i < arrA.Length; i++)
                if (!ValuesEqual(arrA.GetValue(i), arrB.GetValue(i))) return false;
            return true;
        }
        // Structural value-type comparison across distinct collectible ALCs.
        if (a.GetType().IsValueType && b.GetType().IsValueType && a.GetType().FullName == b.GetType().FullName
            && !a.GetType().IsPrimitive && a.GetType() != typeof(decimal))
        {
            var fieldsA = a.GetType().GetFields(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance);
            var fieldsB = b.GetType().GetFields(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance);
            if (fieldsA.Length != fieldsB.Length) return false;
            for (var i = 0; i < fieldsA.Length; i++)
                if (!ValuesEqual(fieldsA[i].GetValue(a), fieldsB[i].GetValue(b))) return false;
            return true;
        }
        return a.Equals(b);
    }

    private static string FormatArgs(object?[] args) => string.Join(", ", args.Select(FormatVal));

    private static string FormatOutcome(ExecutionOutcome o) =>
        o.ExceptionType is not null ? $"throws {o.ExceptionType.Name}" : $"ret={FormatVal(o.ReturnValue)} args=[{FormatArgs(o.PostArgs)}]";

    private static string FormatVal(object? v) => v switch
    {
        null => "null",
        float f => $"{f:R} (0x{BitConverter.SingleToInt32Bits(f):X8})",
        double d => $"{d:R} (0x{BitConverter.DoubleToInt64Bits(d):X16})",
        Array arr => $"[{string.Join(",", Enumerable.Range(0, arr.Length).Select(i => FormatVal(arr.GetValue(i))))}]",
        _ => v.ToString() ?? "?",
    };

    private sealed class CollectibleAlc(string name) : AssemblyLoadContext(name, isCollectible: true)
    {
        protected override Assembly? Load(AssemblyName assemblyName) => null;
    }
}
