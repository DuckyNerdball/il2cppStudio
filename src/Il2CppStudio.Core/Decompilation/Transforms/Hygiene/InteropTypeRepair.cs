using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Repairs declarations C# forbids on an interop type.</summary>
internal static class InteropTypeRepair
{
    /// <summary>
    /// A type marked <c>[ComImport]</c> is a declaration the runtime is supposed to supply: C# forbids it a base type,
    /// a constructor and a destructor (CS0424/CS0669/CS0423). A reconstructed type has lifted bodies instead, so the
    /// interop contract is dropped and the type becomes an ordinary class; the IL2CPP COM base is a runtime-only type
    /// that no reference assembly declares, so it becomes <c>object</c>.
    /// </summary>
    public static void Apply(SyntaxTree tree)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var sections = type.Attributes
                .Where(s => s.Attributes.Any(a => IsNamed(a.Type, "ComImport")))
                .ToList();
            if (sections.Count == 0) continue;
            foreach (var section in sections)
            {
                foreach (var attr in section.Attributes.Where(a => IsNamed(a.Type, "ComImport")).ToList())
                    attr.Remove();
                if (section.Attributes.Count == 0) section.Remove();
            }
            type.BaseTypes.Clear();
        }
    }

    private static bool IsNamed(AstType type, string name)
    {
        var s = type.ToString();
        return s == name || s == name + "Attribute"
            || s.EndsWith("." + name, StringComparison.Ordinal) || s.EndsWith("." + name + "Attribute", StringComparison.Ordinal);
    }
}
