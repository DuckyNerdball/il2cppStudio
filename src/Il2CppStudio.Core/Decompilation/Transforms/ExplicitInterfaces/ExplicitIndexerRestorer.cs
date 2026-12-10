using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Rebuilds an explicit interface indexer from metadata, parameters included.</summary>
internal static class ExplicitIndexerRestorer
{
    /// <summary>Rebuilds a dotted explicit indexer as a real C# indexer using the metadata property's parameters.</summary>
    public static bool Apply(PropertyDeclaration property, string iface, string name, ICompilation compilation)
    {
        if (property.Getter.IsNull && property.Setter.IsNull) return false;
        var metadata = FindMetadataProperty(property, $"{iface}.{name}", compilation);
        if (metadata is null || metadata.Parameters.Count == 0) return false;

        var builder = new TypeSystemAstBuilder();
        var indexer = new IndexerDeclaration
        {
            ReturnType = builder.ConvertType(metadata.ReturnType),
            PrivateImplementationType = new SimpleType(ExplicitMemberNames.Qualified(iface)),
        };
        foreach (var parameter in metadata.Parameters)
            indexer.Parameters.Add(new ParameterDeclaration { Type = builder.ConvertType(parameter.Type), Name = parameter.Name });
        var getter = property.Getter;
        var setter = property.Setter;
        property.ReplaceWith(indexer);
        if (!getter.IsNull) { getter.Remove(); indexer.Getter = getter; }
        if (!setter.IsNull) { setter.Remove(); indexer.Setter = setter; }
        return true;
    }

    private static IProperty? FindMetadataProperty(PropertyDeclaration property, string metadataName, ICompilation compilation)
    {
        var ns = string.Empty;
        var types = new List<string>();
        for (var node = property.Parent; node is not null; node = node.Parent)
        {
            if (node is TypeDeclaration td) types.Insert(0, td.Name);
            else if (node is NamespaceDeclaration nd) ns = string.IsNullOrEmpty(ns) ? nd.Name : $"{nd.Name}.{ns}";
        }
        if (types.Count == 0) return null;

        ITypeDefinition? definition = compilation.MainModule.TopLevelTypeDefinitions
            .FirstOrDefault(t => ExplicitMemberNames.DisplayName(t.Name) == types[0] && t.Namespace == ns);
        for (var i = 1; i < types.Count && definition is not null; i++)
            definition = definition.NestedTypes.FirstOrDefault(t => ExplicitMemberNames.DisplayName(t.Name) == types[i]);
        return definition?.GetProperties(p => p.Name == metadataName).FirstOrDefault();
    }
}
