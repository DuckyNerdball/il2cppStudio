using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Naming and matching of the interface a member belongs to.</summary>
internal static class ExplicitMemberNames
{
    internal static string StripExternAlias(string name) =>
        name.IndexOf("::", StringComparison.Ordinal) is > 0 and var c
        && !name.StartsWith("global::", StringComparison.Ordinal)
            ? name[(c + 2)..]
            : name;

    /// <summary>Metadata name without the generic arity suffix (`FastStack`1` → `FastStack`).</summary>
    internal static string DisplayName(string name) => name.IndexOf('`') is var tick and > 0 ? name[..tick] : name;

    internal static bool SameType(AstType? type, string iface)
    {
        var text = type?.ToString();
        return text is not null && (text == iface || text == Qualified(iface));
    }

    /// <summary>
    /// Fully qualified, so a type declared with a namespace-like name cannot capture the interface — a <c>class System</c>
    /// otherwise makes <c>System.Runtime.CompilerServices.IAsyncStateMachine</c> resolve through it (CS0426) and breaks
    /// the implicit implementation (CS0535/CS0538).
    /// </summary>
    internal static string Qualified(string iface) =>
        iface.StartsWith("global::", StringComparison.Ordinal) ? iface : "global::" + iface;

    internal static string? StateMachineInterfaceName(AstType bt) => bt switch
    {
        SimpleType { TypeArguments.Count: 0, Identifier: "IAsyncStateMachine" } => "System.Runtime.CompilerServices.IAsyncStateMachine",
        SimpleType { TypeArguments.Count: 0, Identifier: "IEnumerator" } => "System.Collections.IEnumerator",
        MemberType { TypeArguments.Count: 0, MemberName: "IAsyncStateMachine" } => "System.Runtime.CompilerServices.IAsyncStateMachine",
        MemberType { TypeArguments.Count: 0, MemberName: "IEnumerator", Target: MemberType { MemberName: "Collections", Target: SimpleType { Identifier: "System" or "global::System" } or MemberType { MemberName: "System" } } } => "System.Collections.IEnumerator",
        _ => null,
    };

    internal static bool ContainsOpenTypeParam(string iface) =>
        iface.Contains("<TKey", StringComparison.Ordinal) || iface.Contains("TValue>", StringComparison.Ordinal)
        || iface.Contains("<T>", StringComparison.Ordinal);

    /// <summary>"System.Collections.Generic.IEnumerator&lt;System.Object&gt;.Current" → (interface, "Current"); null for plain names.</summary>
    internal static (string Interface, string Name)? Split(string member)
    {
        var depth = 0;
        for (var i = member.Length - 1; i > 0; i--)
        {
            var c = member[i];
            if (c == '>') depth++;
            else if (c == '<') depth--;
            else if (c == '.' && depth == 0) return (member[..i], member[(i + 1)..]);
        }
        return null;
    }
}
