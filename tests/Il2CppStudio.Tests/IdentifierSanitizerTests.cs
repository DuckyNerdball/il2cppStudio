using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

public sealed class IdentifierSanitizerTests
{
    [Theory]
    [InlineData("<interval>5__2", "interval__5__2")]
    [InlineData("<>1__state", "__1__state")]
    [InlineData("<>2__current", "__2__current")]
    [InlineData("<>4__this", "__4__this")]
    [InlineData("<>c", "__c")]
    [InlineData("<PrivateImplementationDetails>", "PrivateImplementationDetails")]
    public void CompilerGeneratedAsciiNames_MapToReadableIdentifiers(string original, string expected)
    {
        Assert.True(ExportIdentifierSanitizer.NeedsSanitization(original));
        Assert.Equal(expected, ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Field, original));
    }

    [Fact]
    public void UnicodeControlAndKeywordNames_MapDeterministicallyToHashIdentifiers()
    {
        var t1 = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Type, "\u4E00\u4E01");
        var t2 = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Type, "\u4E00\u4E01");
        var tOther = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Type, "\u0001\u0002");
        var kw = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Field, "class");

        Assert.Equal(t1, t2);
        Assert.StartsWith("Type_", t1);
        Assert.StartsWith("Type_", tOther);
        Assert.NotEqual(t1, tOther);
        Assert.StartsWith("field_", kw);
    }

    [Fact]
    public void ObfuscatedHierarchy_SanitizesDeterministically_PreservesOverridesAndInterfaces_AndCompilesCleanly()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-sanitizer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var dllPath = Path.Combine(dir.FullName, "Obf.dll");
            const string nsName = "ObfNs";
            const string ifaceName = "I\u4E00Contract";
            const string baseName = "Base\u4E01";
            const string derivedName = "Derived\u0001X";
            const string methodName = "Compute\u4E02";
            const string fieldName = "val\u4E03";
            const string paramName = "p\u4E04";

            BuildObfuscatedModule(dllPath, nsName, ifaceName, baseName, derivedName, methodName, fieldName, paramName);

            (Dictionary<string, string> Files, string Tsv) RunPass(string outSubDir)
            {
                using var pe = new PEFile(dllPath);
                var resolver = new UniversalAssemblyResolver(dllPath, false, "netstandard2.1");
                var settings = DecompilerService.CreateSettings();
                var ts = new DecompilerTypeSystem(pe, resolver, settings);
                var dc = new CSharpDecompiler(ts, settings);
                var ctx = ExportSanitizationContext.Empty();
                var files = new Dictionary<string, string>(StringComparer.Ordinal);
                foreach (var fullName in new[] { $"{nsName}.{ifaceName}", $"{nsName}.{baseName}", $"{nsName}.{derivedName}" })
                {
                    var tree = dc.DecompileType(new FullTypeName(fullName));
                    ExportIdentifierSanitizer.Apply(tree, ctx, fullName);
                    IdentifierEscaper.Apply(tree);
                    var writer = new StringWriter();
                    tree.AcceptVisitor(new CSharpOutputVisitor(new TextWriterTokenWriter(writer), settings.CSharpFormattingOptions));
                    var key = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Type, fullName[(nsName.Length + 1)..]) + ".cs";
                    files[key] = writer.ToString();
                }
                var tsvPath = ctx.WriteTsv(Path.Combine(dir.FullName, outSubDir));
                return (files, File.ReadAllText(tsvPath));
            }

            var run1 = RunPass("run1");
            var run2 = RunPass("run2");

            // Byte-identical repeated runs.
            Assert.Equal(run1.Tsv, run2.Tsv);
            Assert.Equal(run1.Files.Keys, run2.Files.Keys);
            foreach (var (k, v) in run1.Files)
                Assert.Equal(v, run2.Files[k]);

            // TSV header and escaped control-char entries.
            var lines = run1.Tsv.Split('\n', StringSplitOptions.RemoveEmptyEntries);
            Assert.Equal("Kind\tOriginal\tSanitized\tScope", lines[0]);
            Assert.True(lines.Length > 1);
            Assert.Contains(lines, l => l.Contains("\\u0001", StringComparison.Ordinal));

            // Base, derived, and interface all share the exact same sanitized method name.
            var expectedMethod = ExportIdentifierSanitizer.ComputeBaseCandidate(SanitizedKind.Method, methodName);
            foreach (var content in run1.Files.Values)
            {
                Assert.Contains(expectedMethod, content);
                Assert.DoesNotContain(methodName, content);
            }

            // Output compiles cleanly with zero syntax and zero binding errors.
            var gate = CompileGate.Check(run1.Files);
            Assert.True(gate.CompilerAvailable);
            Assert.True(gate.SyntaxErrors == 0, string.Join("\n", gate.Diagnostics));
            Assert.True(gate.BindingErrors == 0, string.Join("\n", gate.Diagnostics));

            // Default (sanitizer not invoked) preserves original names untouched.
            using var peRaw = new PEFile(dllPath);
            var resolverRaw = new UniversalAssemblyResolver(dllPath, false, "netstandard2.1");
            var settingsRaw = DecompilerService.CreateSettings();
            var rawCs = new CSharpDecompiler(new DecompilerTypeSystem(peRaw, resolverRaw, settingsRaw), settingsRaw)
                .DecompileTypeAsString(new FullTypeName($"{nsName}.{baseName}"));
            Assert.Contains(methodName, rawCs);
            Assert.Contains(fieldName, rawCs);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    private static void BuildObfuscatedModule(
        string outputPath,
        string nsName,
        string ifaceName,
        string baseName,
        string derivedName,
        string methodName,
        string fieldName,
        string paramName)
    {
        var asm = new AssemblyDefinition("Obf", new Version(1, 0, 0, 0));
        var mod = new ModuleDefinition("Obf.dll");
        asm.Modules.Add(mod);
        var importer = mod.DefaultImporter;
        var corlib = mod.CorLibTypeFactory;
        var objRef = importer.ImportType(typeof(object));
        var objCtor = importer.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!);

        // Interface
        var iface = new TypeDefinition(nsName, ifaceName, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        mod.TopLevelTypes.Add(iface);
        var iMethod = new MethodDefinition(methodName,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.NewSlot | MethodAttributes.Abstract,
            MethodSignature.CreateInstance(corlib.Int32, [corlib.Int32]));
        iMethod.ParameterDefinitions.Add(new ParameterDefinition(1, paramName, 0));
        iface.Methods.Add(iMethod);

        // Base class implementing interface
        var baseType = new TypeDefinition(nsName, baseName, TypeAttributes.Public | TypeAttributes.Class, objRef);
        baseType.Interfaces.Add(new InterfaceImplementation(iface));
        mod.TopLevelTypes.Add(baseType);

        var field = new FieldDefinition(fieldName, FieldAttributes.Public, corlib.Int32);
        baseType.Fields.Add(field);

        var baseCtor = new MethodDefinition(".ctor",
            MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(corlib.Void));
        baseCtor.CilMethodBody = new CilMethodBody();
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Call, objCtor);
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        baseType.Methods.Add(baseCtor);

        var baseMethod = new MethodDefinition(methodName,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(corlib.Int32, [corlib.Int32]));
        baseMethod.ParameterDefinitions.Add(new ParameterDefinition(1, paramName, 0));
        baseMethod.CilMethodBody = new CilMethodBody();
        baseMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        baseMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, field);
        baseMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        baseMethod.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        baseMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        baseType.Methods.Add(baseMethod);

        // Derived class overriding base method
        var derived = new TypeDefinition(nsName, derivedName, TypeAttributes.Public | TypeAttributes.Class, baseType);
        mod.TopLevelTypes.Add(derived);

        var derivedCtor = new MethodDefinition(".ctor",
            MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(corlib.Void));
        derivedCtor.CilMethodBody = new CilMethodBody();
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Call, baseCtor);
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        derived.Methods.Add(derivedCtor);

        var derivedMethod = new MethodDefinition(methodName,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(corlib.Int32, [corlib.Int32]));
        derivedMethod.ParameterDefinitions.Add(new ParameterDefinition(1, paramName, 0));
        derivedMethod.CilMethodBody = new CilMethodBody();
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Call, baseMethod);
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        derivedMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        derived.Methods.Add(derivedMethod);

        mod.Write(outputPath);
    }
}
