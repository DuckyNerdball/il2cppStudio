using AsmResolver.DotNet;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>
/// C# requires equality operators in pairs (CS0216). IL2CPP metadata may carry only one of the pair
/// (the other stripped as unused in the native build); the stub builder synthesizes the missing partner.
/// This pins the invariant over the whole template-build corpus: no stub type may end up unpaired.
/// </summary>
[Collection(TemplateBuildCollection.Name)]
public sealed class PairedOperatorTests(TemplateBuildFixture fx)
{
    [Fact]
    public void StubModules_HavePairedEqualityOperators()
    {
        var ws = fx.Workspace;
        var unpaired = new List<string>();
        var metadataUnpaired = new List<string>();
        var pairedInMetadata = 0;

        foreach (var asm in ws.Model.Assemblies)
        {
            // Only build stubs for assemblies whose metadata has equality operators at all.
            var metadataTypes = asm.Namespaces.SelectMany(n => n.Types).ToList();
            bool HasOp(TypeModel t, string name) => t.Methods.Any(m => m.Name == name);
            if (!metadataTypes.Any(t => HasOp(t, "op_Equality") || HasOp(t, "op_Inequality"))) continue;
            foreach (var t in metadataTypes)
            {
                var eq = HasOp(t, "op_Equality");
                var ne = HasOp(t, "op_Inequality");
                if (eq && ne) pairedInMetadata++;
                else if (eq || ne) metadataUnpaired.Add($"{asm.Name}:{t.FullName}");
            }

            var image = ws.Stubs.FindImage(asm.ImageName);
            if (image < 0) continue;
            var bytes = ws.Decompiler.GetStubImage(image);
            if (bytes is null) continue;
            var module = ModuleDefinition.FromBytes(bytes);
            foreach (var t in module.GetAllTypes())
            {
                var eq = t.Methods.Any(m => m.Name?.Value == "op_Equality");
                var ne = t.Methods.Any(m => m.Name?.Value == "op_Inequality");
                if (eq ^ ne) unpaired.Add($"{asm.Name}:{t.FullName}");
            }
        }

        Assert.True(unpaired.Count == 0,
            "Unpaired equality operators in stubs: " + string.Join(", ", unpaired.Take(10)));
        // The synthesis path is only exercised when the corpus actually has unpaired metadata operators;
        // pairedCount proves the scan found operators at all (guards against a vacuous pass).
        Assert.True(pairedInMetadata + metadataUnpaired.Count > 0,
            "Template build contains no equality operators at all; scan is vacuous.");
    }
}
