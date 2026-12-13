using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A bare type name that only exists as a nested type of a sibling. The IL references the enum
/// <c>Outer/Inner/Kind</c> by its own name, so the emitted reference is
/// <c>Kind.Value</c>; inside <c>Outer</c> that name is not in scope (<c>System.Type</c> wins),
/// and the member access is CS0117. The type is qualified through the nesting chain that is actually in
/// scope (<c>Inner.Kind.Value</c>).
///
/// Only rewritten when the name is not declared in any enclosing scope, the tree declares a nested type of
/// that name with the referenced member, and exactly one such declaration exists.
/// </summary>
public static class NestedTypeQualification
{
    public static void Apply(SyntaxTree tree)
    {
        var declarations = AstWalk.Collect<TypeDeclaration>(tree);
        if (declarations.Count == 0) return;

        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var name = member.Target switch
            {
                TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0 } simple } => simple.Identifier,
                IdentifierExpression identifier => identifier.Identifier,
                _ => null,
            };
            if (name is null || name.Length == 0 || !char.IsUpper(name[0])) continue;

            var scopes = new List<TypeDeclaration>();
            for (AstNode? node = member.Parent; node is not null; node = node.Parent)
                if (node is TypeDeclaration scope) scopes.Add(scope);
            if (scopes.Count == 0) continue;

            // A name that an enclosing (or enclosing-nested) type declares is already in scope.
            var inScope = scopes.Any(s => s.Name == name || s.Members.OfType<TypeDeclaration>().Any(t => t.Name == name));
            if (inScope) continue;

            // A bare identifier can also be a value that happens to be named like the type; only a type reference is
            // qualified. Locals, parameters and any member name shadow the nested type.
            if (member.Target is IdentifierExpression && IsValueName(member, scopes, name)) continue;

            TypeDeclaration? match = null;
            var count = 0;
            foreach (var candidate in declarations)
            {
                if (candidate.Name != name) continue;
                if (candidate.Parent is not TypeDeclaration) continue;
                if (!HasMember(candidate, member.MemberName)) continue;
                match = candidate;
                count++;
            }
            if (count != 1 || match is null) continue;

            var chain = new List<TypeDeclaration>();
            for (var d = match; d is not null; d = d.Parent as TypeDeclaration) chain.Add(d);

            // Anchor at the outermost type whose declaring type is in scope; that is the shortest chain that resolves.
            var start = -1;
            for (var k = chain.Count - 1; k >= 0; k--)
                if (chain[k].Parent is TypeDeclaration parent && scopes.Contains(parent))
                {
                    start = k;
                    break;
                }
            if (start < 0) continue;

            AstType type = new SimpleType(chain[start].Name);
            for (var k = start - 1; k >= 0; k--)
                type = new MemberType { Target = type, MemberName = chain[k].Name };

            member.Target = new TypeReferenceExpression(type);
        }
    }

    private static bool IsValueName(MemberReferenceExpression member, List<TypeDeclaration> scopes, string name)
    {
        foreach (var scope in scopes)
            foreach (var memberNode in scope.Members)
                if (memberNode is EntityDeclaration { Name: var memberName } && memberName == name)
                    return true;

        for (AstNode? node = member.Parent; node is not null; node = node.Parent)
        {
            switch (node)
            {
                case VariableInitializer v when v.Name == name:
                case ParameterDeclaration p when p.Name == name:
                    return true;
                case EntityDeclaration:
                    return false;
            }
        }
        return false;
    }

    private static bool HasMember(TypeDeclaration type, string name)
    {
        foreach (var member in type.Members)
            if (member is EntityDeclaration { Name: var memberName } && memberName == name)
                return true;
        return false;
    }
}

/// <summary>
/// A nested type of a keyword-aliased declaring type prints through the alias:
/// <c>decimal.DecCalc</c> for <c>System.Decimal.DecCalc</c>. A keyword alias cannot be
/// qualified in a type position,
/// so the declaration does not parse at all (CS1026/CS1002) — or, in a type-argument
/// position, parses as a member access on the type (CS0119). Rewrite the alias root of
/// such a chain to the full <c>System.&lt;Type&gt;</c> name. MemberType nodes only occur in
/// type positions, so expression uses of the alias (<c>string.Concat</c>) are untouched.
/// </summary>
public static class KeywordNestedTypeQualification
{
    private static readonly Dictionary<string, string> KeywordToSystemType = new(StringComparer.Ordinal)
    {
        ["bool"] = "Boolean",
        ["byte"] = "Byte",
        ["sbyte"] = "SByte",
        ["char"] = "Char",
        ["decimal"] = "Decimal",
        ["double"] = "Double",
        ["float"] = "Single",
        ["int"] = "Int32",
        ["uint"] = "UInt32",
        ["long"] = "Int64",
        ["ulong"] = "UInt64",
        ["object"] = "Object",
        ["short"] = "Int16",
        ["ushort"] = "UInt16",
        ["string"] = "String",
    };

    public static void Apply(SyntaxTree tree)
    {
        foreach (var member in AstWalk.Collect<MemberType>(tree).ToList())
        {
            if (member.Target is not PrimitiveType primitive) continue;
            if (!KeywordToSystemType.TryGetValue(primitive.Keyword, out var systemName)) continue;
            if (member.MemberName.Length == 0 || !char.IsUpper(member.MemberName[0])) continue;
            member.Target.ReplaceWith(new MemberType { Target = new SimpleType("System"), MemberName = systemName });
        }
    }
}

/// <summary>
/// A bare type name that is ambiguous across the file's usings (<c>Event</c> from both
/// <c>SomePlugin.Report</c> and <c>UnityEngine</c>) binds to the wrong type or not at all
/// (CS0104/CS0117, and CS0535 when the wrong binding breaks an interface implementation).
/// When the resolved symbol is known and its simple name has more than one candidate in
/// scope (file usings, enclosing namespace chain, global), qualify it with its namespace —
/// relative to the enclosing namespace when that resolves the same way.
/// </summary>
public static class AmbiguousTypeQualification
{
    private sealed class NameIndex(MetadataModel model)
    {
        internal readonly Dictionary<string, List<TypeModel>> TopLevelTypes = model.Types
            .Where(t => t.DeclaringType is null)
            .GroupBy(t => t.Name, StringComparer.Ordinal)
            .ToDictionary(g => g.Key, g => g.ToList(), StringComparer.Ordinal);
        internal readonly HashSet<string> SystemParents = model.Types
            .Select(t => t.Namespace).Distinct(StringComparer.Ordinal)
            .SelectMany(EnclosingNamespaces)
            .Where(ns => ns.EndsWith(".System", StringComparison.Ordinal))
            .Select(ns => ns[..^7]).ToHashSet(StringComparer.Ordinal);
    }

    private static IEnumerable<string> EnclosingNamespaces(string ns)
    {
        for (var end = ns.Length; end > 0; end = ns.LastIndexOf('.', end - 1))
            yield return ns[..end];
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MetadataModel, NameIndex> Names = new();

    public static void Apply(SyntaxTree tree, ICompilation? compilation, MetadataModel model,
        IReadOnlySet<string>? coreReferenceTypeNames = null)
    {
        var scope = new HashSet<string>(StringComparer.Ordinal) { "" };
        foreach (var u in AstWalk.Collect<UsingDeclaration>(tree))
            if (u.Namespace is { Length: > 0 } ns) scope.Add(ns);
        var enclosing = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        for (var ns = enclosing; ns.Length > 0;)
        {
            scope.Add(ns);
            var cut = ns.LastIndexOf('.');
            ns = cut < 0 ? "" : ns[..cut];
        }

        var index = Names.GetValue(model, static m => new NameIndex(m));
        var byName = index.TopLevelTypes;

        foreach (var simple in AstWalk.Collect<SimpleType>(tree).ToList())
        {
            var name = simple.Identifier;
            if (name.Length == 0 || !byName.TryGetValue(name, out var sameName)) continue;
            var candidates = sameName
                .Where(t => scope.Contains(t.Namespace))
                .Select(t => t.FullName)
                .Distinct(StringComparer.Ordinal)
                .ToList();
            // Compile references can contain a BCL type stripped out of the
            // IL2CPP metadata. Check the actual namespaces in scope for static
            // receivers before assuming their simple names are unambiguous.
            if (candidates.Count == 1 && coreReferenceTypeNames is not null
                && simple.Parent is TypeReferenceExpression { Parent: MemberReferenceExpression })
            {
                foreach (var ns in scope)
                {
                    var fullName = ns.Length == 0 ? name : ns + "." + name;
                    if (coreReferenceTypeNames.Contains(fullName) && !candidates.Contains(fullName))
                        candidates.Add(fullName);
                }
            }
            if (candidates.Count == 1) continue;
            var resolved = simple.Annotation<TypeResolveResult>()?.Type?.GetDefinition()
                ?? (simple.Parent as TypeReferenceExpression)?.Annotation<TypeResolveResult>()?.Type?.GetDefinition();
            string? resolvedFullName = resolved?.FullName;
            if (resolved is null && simple.Parent is TypeReferenceExpression tre
                && tre.Parent is MemberReferenceExpression mr && mr.Target == tre)
            {
                resolved = mr.Annotation<MemberResolveResult>()?.Member?.DeclaringTypeDefinition;
                resolvedFullName = resolved?.FullName;
                if (resolvedFullName is null && mr.Parent is InvocationExpression inv2)
                {
                    resolved = (inv2.Annotation<InvocationResolveResult>()?.Member as IMethod)?.DeclaringTypeDefinition;
                    resolved ??= inv2.Annotations.OfType<ICSharpCode.Decompiler.IL.CallInstruction>()
                        .FirstOrDefault()?.Method.DeclaringTypeDefinition;
                    resolvedFullName = resolved?.FullName;
                }
                if (resolvedFullName is null && (mr.GetSymbol() as IMethod)?.DeclaringTypeDefinition?.FullName is { } symFull)
                    resolvedFullName = symFull;
                if (resolvedFullName is null)
                    resolvedFullName = (mr.GetSymbol() as IField)?.DeclaringTypeDefinition?.FullName;
                if (resolvedFullName is null)
                {
                    // Synthesized member references carry no annotation: if exactly one
                    // candidate in scope declares the accessed member, it is the only
                    // possible target of the access.
                    var declaring = sameName
                        .Where(t => scope.Contains(t.Namespace)
                            && (t.Fields.Any(f => f.Name == mr.MemberName)
                                || t.Properties.Any(p => p.Name == mr.MemberName)
                                || t.Events.Any(e => e.Name == mr.MemberName)
                                || t.Methods.Any(m => m.Name == mr.MemberName)))
                        .ToList();
                    if (declaring.Count == 1) resolvedFullName = declaring[0].FullName;
                    else if (declaring.Count == 0)
                    {
                        // No in-scope type declares the member: a unique model-wide
                        // declarer is still the only possible target (the zero-candidate
                        // qualification below then names its namespace explicitly).
                        var globalDeclaring = sameName
                            .Where(t => t.Fields.Any(f => f.Name == mr.MemberName)
                                || t.Properties.Any(p => p.Name == mr.MemberName)
                                || t.Events.Any(e => e.Name == mr.MemberName)
                                || t.Methods.Any(m => m.Name == mr.MemberName))
                            .ToList();
                        if (globalDeclaring.Count == 1) resolvedFullName = globalDeclaring[0].FullName;
                    }
                }
            }
            if (resolvedFullName is null || resolved?.DeclaringTypeDefinition is not null) continue;
            string[] segments;
            if (candidates.Count == 0)
            {
                // No in-scope candidate: the simple name does not bind at all (CS0103)
                // unless the resolved type is the unique same-named model type, in
                // which case qualify it directly with its namespace.
                if (sameName.Count(t => t.FullName == resolvedFullName) != 1) continue;
                var resolvedNs = resolvedFullName.Length == name.Length
                    ? ""
                    : resolvedFullName[..^(name.Length + 1)];
                if (resolvedNs.Length == 0) continue;
                segments = enclosing.Length > 0 && resolvedNs.StartsWith(enclosing + ".", StringComparison.Ordinal)
                    ? resolvedNs[(enclosing.Length + 1)..].Split('.').Concat([name]).ToArray()
                    : resolvedNs.Split('.').Concat([name]).ToArray();
            }
            else if (QualificationSegments(resolvedFullName, name, candidates, enclosing) is { } segs)
                segments = segs;
            else continue;

            AstType qualified = new SimpleType(segments[0]);
            for (var i = 1; i < segments.Length; i++)
                qualified = new MemberType { Target = qualified, MemberName = segments[i] };
            foreach (var ta in simple.TypeArguments.ToList())
            {
                ta.Detach();
                qualified.AddChild(ta, Roles.TypeArgument);
            }
            simple.ReplaceWith(qualified);
        }

        // Synthesized member references can carry the type as a bare identifier
        // (`SomeEnum.SomeMember` with Target = IdentifierExpression): no
        // AstType node exists for the SimpleType loop above, and the name does not
        // bind when its namespace is outside the file's scope (CS0103). When exactly
        // one same-named model type declares the accessed member, qualify it.
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree).ToList())
        {
            if (mr.Target is not IdentifierExpression idExpr) continue;
            var idName = idExpr.Identifier;
            if (idName.Length == 0 || !byName.TryGetValue(idName, out var sameNamed)) continue;
            if (sameNamed.Any(t => scope.Contains(t.Namespace))) continue;
            var declaring = sameNamed
                .Where(t => t.Fields.Any(f => f.Name == mr.MemberName)
                    || t.Properties.Any(p => p.Name == mr.MemberName)
                    || t.Events.Any(e => e.Name == mr.MemberName)
                    || t.Methods.Any(m => m.Name == mr.MemberName))
                .ToList();
            if (declaring.Count != 1) continue;
            var fullName = declaring[0].FullName;
            var resolvedNs = fullName.Length == idName.Length
                ? ""
                : fullName[..^(idName.Length + 1)];
            if (resolvedNs.Length == 0) continue;
            var segs = enclosing.Length > 0 && resolvedNs.StartsWith(enclosing + ".", StringComparison.Ordinal)
                ? resolvedNs[(enclosing.Length + 1)..].Split('.').Concat([idName]).ToArray()
                : resolvedNs.Split('.').Concat([idName]).ToArray();
            AstType qualifiedType = new SimpleType(segs[0]);
            for (var i = 1; i < segs.Length; i++)
                qualifiedType = new MemberType { Target = qualifiedType, MemberName = segs[i] };
            mr.Target = new TypeReferenceExpression(qualifiedType);
        }

        // Primitive type arguments printed by full name (e.g. IEnumerator<System.Object> in an
        // explicit implementation spec) can resolve against an enclosing namespace that shadows
        // the System segment, even under a global:: prefix on the outer name. Keywords always
        // bind to the corlib primitives.
        // Explicit-implementation names embed full primitive type names; the printer derives
        // the spec from the declaration name, so keyword-normalizing it here fixes specs like
        // IEnumerator<System.Object> that would otherwise resolve against enclosing namespaces.
        foreach (var decl in tree.Descendants.OfType<EntityDeclaration>().ToList())
        {
            if (!decl.Name.Contains('<')) continue;
            var rewritten = StubAssemblyBuilder.ExplicitImplKeywordName(decl.Name);
            if (rewritten != decl.Name) decl.Name = rewritten;
        }
        foreach (var simple in tree.Descendants.OfType<SimpleType>().ToList())
            ReplacePrimitiveTypeArguments(simple.TypeArguments);
        foreach (var member in tree.Descendants.OfType<MemberType>().ToList())
            ReplacePrimitiveTypeArguments(member.TypeArguments);

        // A type chain rooted at the corlib System namespace (System.SomeType,
        // System.Reflection.*) binds to a same-named enclosing namespace when the assembly
        // declares one, naming types that do not exist there (CS0234). Root such chains at
        // global::System in that case.
        if (EnclosingNamespaces(enclosing).Any(index.SystemParents.Contains))
        {
            foreach (var member in tree.Descendants.OfType<MemberType>().ToList())
            {
                if (member.Ancestors.Any(a => a is UsingDeclaration)) continue;
                MemberType rootMember = member;
                while (rootMember.Target is MemberType parent) rootMember = parent;
                if (rootMember.Target is SimpleType { Identifier: "System" })
                    rootMember.Target = new MemberType { Target = new SimpleType("global"), IsDoubleColon = true, MemberName = "System" };
            }
        }
    }

    private static void ReplacePrimitiveTypeArguments(AstNodeCollection<AstType> args)
    {
        foreach (var arg in args.ToList())
        {
            if (FullNameOf(arg) is { } full && PrimitiveKeywordByFullName.TryGetValue(full, out var keyword))
                arg.ReplaceWith(new SimpleType(keyword));
        }
    }

    private static string? FullNameOf(AstType type) => type switch
    {
        SimpleType simple => simple.Identifier,
        MemberType { TypeArguments.Count: 0 } member => FullNameOf(member.Target) is { } root ? root + "." + member.MemberName : null,
        _ => null,
    };

    private static readonly Dictionary<string, string> PrimitiveKeywordByFullName = new(StringComparer.Ordinal)
    {
        ["System.Object"] = "object", ["System.String"] = "string", ["System.Boolean"] = "bool",
        ["System.Int32"] = "int", ["System.UInt32"] = "uint", ["System.Int64"] = "long", ["System.UInt64"] = "ulong",
        ["System.Int16"] = "short", ["System.UInt16"] = "ushort", ["System.Byte"] = "byte", ["System.SByte"] = "sbyte",
        ["System.Single"] = "float", ["System.Double"] = "double", ["System.Char"] = "char", ["System.Decimal"] = "decimal",
    };

    /// <summary>
    /// The namespace segments to prefix <paramref name="simpleName"/> with, or null when no
    /// qualification is needed (unambiguous, or the resolved type is not among the candidates).
    /// Relative to the enclosing namespace when the resolved namespace is nested inside it.
    /// </summary>
    internal static string[]? QualificationSegments(string resolvedFullName, string simpleName,
        IReadOnlyList<string> candidateFullNames, string enclosingNamespace)
    {
        if (candidateFullNames.Count <= 1 || !candidateFullNames.Contains(resolvedFullName)) return null;
        var resolvedNs = resolvedFullName.Length == simpleName.Length
            ? ""
            : resolvedFullName[..^(simpleName.Length + 1)];
        if (resolvedNs.Length == 0) return null;
        if (enclosingNamespace.Length > 0 && resolvedNs.StartsWith(enclosingNamespace + ".", StringComparison.Ordinal))
            return resolvedNs[(enclosingNamespace.Length + 1)..].Split('.').Concat([simpleName]).ToArray();
        return resolvedNs.Split('.').Concat([simpleName]).ToArray();
    }
}
