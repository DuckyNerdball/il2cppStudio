using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Project reference closure: metadata closure plus stub-discovered assemblies plus the assemblies
/// named only in the signatures of types this assembly actually references from its direct
/// dependencies (the CS0012 shape — e.g. an interface in a delegate's Invoke signature).
/// </summary>
[Collection(TemplateBuildCollection.Name)]
public sealed class ProjectReferenceTests(TemplateBuildFixture fx)
{
    private static TypeModel Type(string ns, string name, string image) => new()
    {
        Index = 0, Name = name, Namespace = ns, Token = 0, Flags = 0, Raw = default,
        GenericParameters = [], ImageName = image,
    };

    [Fact]
    public void PreferredDuplicateHomes_AddsAccessibleHomeForReferencedNonHomeCopy()
    {
        var stats = new MetadataStatistics("39", "6000.0", 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        var model = new MetadataModel(
            [
                new AssemblyModel(0, "MiniJSON", "1.0.0.0", "", "", "MiniJSON.dll", [],
                    [new NamespaceModel("MiniJSON", [Type("MiniJSON", "Json", "MiniJSON.dll")])], 1),
                new AssemblyModel(1, "Assembly-CSharp-firstpass", "1.0.0.0", "", "", "Assembly-CSharp-firstpass.dll", [],
                    [new NamespaceModel("MiniJSON", [Type("MiniJSON", "Json", "Assembly-CSharp-firstpass.dll")])], 1),
            ], [], stats);

        var homes = ProjectReferences.PreferredDuplicateHomes(model, "Consumer",
            [("MiniJSON.Json", "MiniJSON"), ("MiniJSON.Json", "Assembly-CSharp-firstpass"), ("Other.Type", "MiniJSON")]);

        Assert.Equal(["Assembly-CSharp-firstpass"], homes);
        Assert.Empty(ProjectReferences.PreferredDuplicateHomes(model, "Assembly-CSharp-firstpass", [("MiniJSON.Json", "MiniJSON")]));
    }

    [Fact]
    public void DependenciesOf_AddsSignatureScopeAssembliesBeyondMetadataClosure()
    {
        var ws = fx.Workspace;
        var cases = new List<string>();
        string? pinnedConsumer = null;
        string? pinnedExtra = null;

        foreach (var asm in ws.Model.Assemblies)
        {
            var closure = AssemblyClosure.Of(ws.Model, asm).Select(a => a.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
            var deps = ProjectReferences.DependenciesOf(ws, asm).Select(a => a.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
            Assert.True(closure.IsSubsetOf(deps), $"{asm.Name}: metadata closure not fully contained in dependencies");
            var extra = deps.Except(closure).OrderBy(x => x, StringComparer.OrdinalIgnoreCase).ToList();
            if (extra.Count > 0)
            {
                cases.Add($"{asm.Name} -> [{string.Join(", ", extra)}]");
                pinnedConsumer ??= asm.Name;
                pinnedExtra ??= extra[0];
            }
        }

        Assert.True(pinnedConsumer is not null,
            "No assembly in the template build gains a signature-scope dependency; cases: " + string.Join("; ", cases));
    }
}
