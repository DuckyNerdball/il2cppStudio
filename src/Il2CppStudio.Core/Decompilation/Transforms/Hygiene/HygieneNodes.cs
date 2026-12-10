using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Small node helpers shared by the hygiene passes.</summary>
internal static class HygieneNodes
{
    internal static string JoinTypes(AstNodeCollection<ParameterDeclaration> parameters) =>
        string.Join(",", parameters.Select(p => p.Type.ToString()));
}
