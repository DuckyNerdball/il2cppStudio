using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;

namespace Il2CppStudio.Tests;

public sealed class ReferenceNullComparisonsTests
{
    [Fact]
    public void NullTestsOnReferenceTypesWithConversionsUseATypeTest()
    {
        var output = Decompile(typeof(ConvertibleReference));

        Assert.Contains("return !(value is object);", output);
        Assert.Contains("return value is object;", output);
        Assert.Contains("return value == null;", output);
    }

    [Fact]
    public void NullTestsOnReferenceTypesWithBooleanConversionsKeepTheComparison()
    {
        var output = Decompile(typeof(BooleanConvertibleReference));

        Assert.Contains("return value == null;", output);
    }

    private static string Decompile(Type fixture)
    {
        var decompiler = new CSharpDecompiler(fixture.Assembly.Location, DecompilerService.CreateSettings());
        decompiler.ILTransforms.Add(new ReferenceNullComparisons());
        return decompiler.DecompileTypeAsString(new FullTypeName(fixture.FullName!));
    }

    private sealed class ConvertibleReference
    {
        public static implicit operator ConvertibleReference(string value) => new();

        public static bool IsMissing(ConvertibleReference? value) => value is null;

        public static bool IsPresent(ConvertibleReference? value) => value is not null;

        public static bool IsOrdinaryReferenceMissing(object? value) => value is null;
    }

    private sealed class BooleanConvertibleReference
    {
        public static implicit operator bool(BooleanConvertibleReference value) => true;

        public static bool IsMissing(BooleanConvertibleReference? value) => value is null;
    }
}
