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
