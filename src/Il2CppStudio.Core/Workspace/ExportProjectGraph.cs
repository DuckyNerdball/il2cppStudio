using System.Security.Cryptography;
using System.Text;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Decides, for one export, which cross-assembly dependencies become MSBuild
/// <c>ProjectReference</c>s (so an editor loads the sibling reconstructed source and
/// member navigation / find-references cross assembly boundaries) and which stay
/// plain references to the exported stub DLLs.
///
/// A dependency becomes a project reference only when it is exported in the same
/// run with its own project, is not a BCL assembly (those keep the pristine
/// reference the compile gate binds against), and does not sit in the same
/// strongly connected component as the consumer: MSBuild rejects circular
/// project references, and mutually referencing assemblies are common in
/// IL2CPP builds, so cycle members keep referencing each other's stub DLLs.
/// The resulting project graph is therefore always acyclic.
/// </summary>
public static class ExportProjectGraph
{
    /// <summary>One exported assembly as the graph sees it.</summary>
    /// <param name="Name">Assembly simple name (metadata-derived, untrusted).</param>
    /// <param name="DirectorySegment">Sanitized unique folder segment under the export root.</param>
    /// <param name="ImageName">Stub DLL file name, dropped from references when project-referenced.</param>
    /// <param name="HasProject">True when this export writes a .csproj for the assembly.</param>
    /// <param name="IsBcl">True for BCL assemblies, which never become project references.</param>
    public sealed record Node(string Name, string DirectorySegment, string ImageName, bool HasProject, bool IsBcl)
    {
        /// <summary>Project file name inside <see cref="DirectorySegment"/>, matching ProjectFileWriter.</summary>
        public string ProjectFileName => SafePath.SanitizeSegment(Name) + ".csproj";

        /// <summary>Project path relative to the export root, forward slashes (MSBuild accepts both).</summary>
        public string ProjectRelativePath => DirectorySegment + "/" + ProjectFileName;
    }

    /// <summary>Per-assembly outcome: project references to emit, stub files to drop, friend assemblies.</summary>
    public sealed record Links(
        IReadOnlyList<string> ProjectReferencePaths,
        IReadOnlySet<string> StubFileNamesToDrop,
        IReadOnlyList<string> InternalsVisibleTo)
    {
        public static readonly Links None = new([], new HashSet<string>(), []);
    }

    /// <summary>
    /// Computes links for every node. <paramref name="dependenciesByName"/> maps an
    /// assembly name to the names it depends on (the full reference closure, as
    /// <see cref="ProjectReferences"/> materializes); names that are not exported
    /// nodes are ignored here and stay stub/BCL references.
    /// </summary>
    public static IReadOnlyDictionary<string, Links> Compute(
        IReadOnlyList<Node> nodes,
        IReadOnlyDictionary<string, IReadOnlyList<string>> dependenciesByName)
    {
        var byName = new Dictionary<string, Node>(StringComparer.OrdinalIgnoreCase);
        foreach (var node in nodes) byName.TryAdd(node.Name, node);

        // Edges only between exported, project-bearing, non-BCL assemblies: those
        // are the only candidates for project references, hence the only edges
        // that could form a circular project reference.
        bool Eligible(Node n) => n.HasProject && !n.IsBcl;
        var edges = new Dictionary<string, List<string>>(StringComparer.OrdinalIgnoreCase);
        foreach (var node in nodes)
        {
            var list = new List<string>();
            if (Eligible(node) && dependenciesByName.TryGetValue(node.Name, out var deps))
            {
                var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
                foreach (var depName in deps)
                {
                    if (!byName.TryGetValue(depName, out var dep) || !Eligible(dep)) continue;
                    if (dep.Name.Equals(node.Name, StringComparison.OrdinalIgnoreCase)) continue;
                    if (seen.Add(dep.Name)) list.Add(dep.Name);
                }
            }
            edges[node.Name] = list;
        }

        var component = StronglyConnectedComponents(nodes.Select(n => n.Name), edges);

        var projectRefs = nodes.ToDictionary(n => n.Name, _ => new List<string>(), StringComparer.OrdinalIgnoreCase);
        var dropStubs = nodes.ToDictionary(n => n.Name,
            _ => new HashSet<string>(StringComparer.OrdinalIgnoreCase), StringComparer.OrdinalIgnoreCase);
        var friends = nodes.ToDictionary(n => n.Name, _ => new List<string>(), StringComparer.OrdinalIgnoreCase);

        foreach (var node in nodes)
        {
            foreach (var depName in edges[node.Name])
            {
                if (component[depName] == component[node.Name]) continue; // cycle: stub reference stays
                var dep = byName[depName];
                projectRefs[node.Name].Add("../" + dep.ProjectRelativePath);
                dropStubs[node.Name].Add(dep.ImageName);
                // The stub DLL this replaces is publicized, so reconstructed
                // consumers may name the dependency's internal types. Grant the
                // same access from source, or binding regresses to CS0122.
                friends[dep.Name].Add(node.Name);
            }
        }

        var result = new Dictionary<string, Links>(StringComparer.OrdinalIgnoreCase);
        foreach (var node in nodes)
        {
            result[node.Name] = new Links(
                projectRefs[node.Name].OrderBy(p => p, StringComparer.OrdinalIgnoreCase).ToList(),
                dropStubs[node.Name],
                friends[node.Name].OrderBy(n => n, StringComparer.OrdinalIgnoreCase).ToList());
        }
        return result;
    }

    /// <summary>Iterative Kosaraju; returns a component id per name.</summary>
    private static Dictionary<string, int> StronglyConnectedComponents(
        IEnumerable<string> names, IReadOnlyDictionary<string, List<string>> edges)
    {
        var order = new List<string>();
        var visited = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var start in names)
        {
            if (!visited.Add(start)) continue;
            var stack = new Stack<(string Name, int Child)>();
            stack.Push((start, 0));
            while (stack.Count > 0)
            {
                var (name, child) = stack.Pop();
                var children = edges.TryGetValue(name, out var list) ? list : [];
                if (child < children.Count)
                {
                    stack.Push((name, child + 1));
                    if (visited.Add(children[child])) stack.Push((children[child], 0));
                }
                else
                {
                    order.Add(name);
                }
            }
        }

        var reverse = new Dictionary<string, List<string>>(StringComparer.OrdinalIgnoreCase);
        foreach (var (from, tos) in edges)
            foreach (var to in tos)
            {
                if (!reverse.TryGetValue(to, out var list)) reverse[to] = list = [];
                list.Add(from);
            }

        var component = new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase);
        var nextId = 0;
        for (var i = order.Count - 1; i >= 0; i--)
        {
            if (component.ContainsKey(order[i])) continue;
            var stack = new Stack<string>();
            stack.Push(order[i]);
            component[order[i]] = nextId;
            while (stack.Count > 0)
            {
                var name = stack.Pop();
                if (!reverse.TryGetValue(name, out var preds)) continue;
                foreach (var pred in preds)
                    if (component.TryAdd(pred, nextId)) stack.Push(pred);
            }
            nextId++;
        }
        return component;
    }

    /// <summary>
    /// Classic .sln text listing every project-bearing node, so opening the export
    /// root in an editor loads all projects at once instead of loose files.
    /// Project GUIDs are derived from the relative path, so re-exports are stable.
    /// Display names and paths use the sanitized segments only; a hostile assembly
    /// name cannot break out of the quoted .sln fields.
    /// </summary>
    public static string BuildSolutionText(IReadOnlyList<Node> nodes)
    {
        const string csharpProjectType = "{9A19103F-16F7-4668-BE54-9A1E7A4F7556}";
        var projects = nodes.Where(n => n.HasProject)
            .OrderBy(n => n.ProjectRelativePath, StringComparer.OrdinalIgnoreCase)
            .ToList();
        var sb = new StringBuilder();
        sb.AppendLine();
        sb.AppendLine("Microsoft Visual Studio Solution File, Format Version 12.00");
        sb.AppendLine("# Generated by Il2CppStudio: one project per exported assembly.");
        foreach (var node in projects)
        {
            var guid = ProjectGuid(node.ProjectRelativePath);
            var display = SafePath.SanitizeSegment(node.Name).Replace("\"", "_");
            var path = node.ProjectRelativePath.Replace('/', '\\').Replace("\"", "_");
            sb.AppendLine($"Project(\"{csharpProjectType}\") = \"{display}\", \"{path}\", \"{guid}\"");
            sb.AppendLine("EndProject");
        }
        sb.AppendLine("Global");
        sb.AppendLine("\tGlobalSection(SolutionConfigurationPlatforms) = preSolution");
        sb.AppendLine("\t\tDebug|Any CPU = Debug|Any CPU");
        sb.AppendLine("\t\tRelease|Any CPU = Release|Any CPU");
        sb.AppendLine("\tEndGlobalSection");
        sb.AppendLine("\tGlobalSection(ProjectConfigurationPlatforms) = postSolution");
        foreach (var node in projects)
        {
            var guid = ProjectGuid(node.ProjectRelativePath);
            foreach (var config in new[] { "Debug", "Release" })
            {
                sb.AppendLine($"\t\t{guid}.{config}|Any CPU.ActiveCfg = {config}|Any CPU");
                sb.AppendLine($"\t\t{guid}.{config}|Any CPU.Build.0 = {config}|Any CPU");
            }
        }
        sb.AppendLine("\tEndGlobalSection");
        sb.AppendLine("EndGlobal");
        return sb.ToString();
    }

    private static string ProjectGuid(string relativePath)
    {
        var hash = SHA256.HashData(Encoding.UTF8.GetBytes("il2cppstudio-export-project\0" + relativePath));
        return "{" + new Guid(hash.AsSpan(0, 16)).ToString("D").ToUpperInvariant() + "}";
    }
}
