using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

[Collection(TemplateBuildCollection.Name)]
public sealed class AnnotationScriptExporterTests(TemplateBuildFixture fx)
{
    [Fact]
    public void Export_GeneratesValidIdaAndGhidraAnnotationScripts()
    {
        var ws = fx.Workspace;
        var outDir = Path.Combine(Path.GetTempPath(), $"il2cpp_scripts_{Guid.NewGuid():N}");
        try
        {
            var summary = AnnotationScriptExporter.Export(ws, outDir);

            Assert.NotNull(summary.IdaScriptPath);
            Assert.NotNull(summary.GhidraScriptPath);
            Assert.True(File.Exists(summary.IdaScriptPath));
            Assert.True(File.Exists(summary.GhidraScriptPath));
            Assert.True(summary.MethodCount > 100);
            Assert.True(summary.StringLiteralCount > 10);
            Assert.True(summary.TypeCommentCount > 10);

            var ida = File.ReadAllText(summary.IdaScriptPath);
            Assert.Contains("idaapi.get_imagebase()", ida);
            Assert.Contains("ida_funcs.add_func(ea)", ida);
            Assert.Contains("ida_name.set_name", ida);
            Assert.Contains("ida_funcs.set_func_cmt", ida);
            Assert.Contains("YouWonScript_Update", ida);
            Assert.Contains("StringLiteral_", ida);

            var ghidra = File.ReadAllText(summary.GhidraScriptPath);
            Assert.Contains("# @category Il2CppStudio", ghidra);
            Assert.Contains("from ghidra.program.model.symbol import SourceType", ghidra);
            Assert.Contains("createFunction(addr, name)", ghidra);
            Assert.Contains("createLabel(addr, name, True)", ghidra);
            Assert.Contains("setPlateComment(addr, comment)", ghidra);
            Assert.Contains("YouWonScript_Update", ghidra);
            Assert.Contains("StringLiteral_", ghidra);
        }
        finally
        {
            if (Directory.Exists(outDir))
                Directory.Delete(outDir, recursive: true);
        }
    }

    [Fact]
    public void PyStr_And_SanitizeIdentifier_HandleSpecialAndUnicodeCharactersSafely()
    {
        var escaped = AnnotationScriptExporter.PyStr("a\"b\\c\nd\te\u00e9\u3042");
        Assert.Equal("\"a\\\"b\\\\c\\nd\\te\\xe9\\u3042\"", escaped);

        Assert.Equal("_123_Foo_Bar", AnnotationScriptExporter.SanitizeIdentifier("123.Foo<Bar"));
    }
}
