using System.Diagnostics.CodeAnalysis;
using System.Collections.Concurrent;
using System.Runtime.CompilerServices;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Shape-based compile repairs for erased generic collection locals and wide native integrals.
/// Kept separate from <see cref="CompileFixups"/> so these later additions do not grow the god file.
/// </summary>
internal static class ErasedCollectionRepairs
{
    private sealed class NodeScan
    {
        public List<MemberReferenceExpression> Members { get; } = [];
        public List<AssignmentExpression> Assignments { get; } = [];
        public List<VariableDeclarationStatement> Declarations { get; } = [];
        public List<ReturnStatement> Returns { get; } = [];
        public List<InvocationExpression> Invocations { get; } = [];
        public List<ObjectCreateExpression> Creations { get; } = [];
        public List<FieldDeclaration> Fields { get; } = [];
    }

    private sealed class IntegralScan
    {
        public List<AssignmentExpression> Assignments { get; } = [];
        public List<VariableDeclarationStatement> Declarations { get; } = [];
    }

    // One pre-order walk collects every node kind these repairs match. The rewrites only wrap
    // expressions inside the collected nodes; they never add or remove assignments, declarations
    // or returns. One walk is therefore equivalent to separate Collect calls, without rescans.
    private static NodeScan ScanNodes(SyntaxTree tree)
    {
        var scan = new NodeScan();
        AstWalk.ForEachNode(tree, node =>
        {
            switch (node)
            {
                case MemberReferenceExpression member: scan.Members.Add(member); break;
                case AssignmentExpression assignment: scan.Assignments.Add(assignment); break;
                case VariableDeclarationStatement declaration: scan.Declarations.Add(declaration); break;
                case ReturnStatement ret: scan.Returns.Add(ret); break;
                case InvocationExpression inv: scan.Invocations.Add(inv); break;
                case ObjectCreateExpression creation: scan.Creations.Add(creation); break;
                case FieldDeclaration field: scan.Fields.Add(field); break;
            }
        });
        return scan;
    }

    private static IntegralScan ScanIntegralNodes(SyntaxTree tree)
    {
        var scan = new IntegralScan();
        AstWalk.ForEachNode(tree, node =>
        {
            switch (node)
            {
                case AssignmentExpression assignment: scan.Assignments.Add(assignment); break;
                case VariableDeclarationStatement declaration: scan.Declarations.Add(declaration); break;
            }
        });
        return scan;
    }

    /// <summary>
    /// Runs the adjacent dictionary-member and incompatible-collection repairs on one shared tree
    /// walk. The later narrow-integral repair stays a separate walk because intervening passes can
    /// still rewrite assignments before it runs.
    /// </summary>
    internal static void ApplyEarly(SyntaxTree tree, ICompilation? compilation = null)
    {
        var scan = ScanNodes(tree);
        FixDictionaryMembers(scan.Members);
        CastIncompatibleCollections(scan.Assignments, scan.Declarations, scan.Returns, scan.Invocations, scan.Creations, scan.Fields, compilation);
    }

    /// <summary>
    /// A dictionary <c>Values</c>/<c>Keys</c> member access whose receiver was erased to <c>object</c> does
    /// not bind (CS1061). When the surrounding cast already names <c>Dictionary&lt;K,V&gt;.KeyCollection</c> or
    /// <c>ValueCollection</c>, that cast's dictionary type is the concrete receiver the member belongs to.
    /// </summary>
    internal static void FixErasedDictionaryMemberAccess(SyntaxTree tree) =>
        FixDictionaryMembers(ScanNodes(tree).Members);

    private static void FixDictionaryMembers(List<MemberReferenceExpression> members)
    {
        foreach (var member in members)
        {
            if (member.Parent is null || member.Target is null) continue;
            if (member.MemberName is not ("Values" or "Keys")) continue;
            var receiverType = member.Target.Annotation<ResolveResult>()?.Type
                ?? member.Target.Annotation<LocalResolveResult>()?.Type;
            if (receiverType is not null && !receiverType.IsKnownType(KnownTypeCode.Object)) continue;
            // Follow only wrapper casts/parentheses from the member expression itself. A member nested
            // inside another call or binary expression is not the operand of this collection cast.
            var repaired = false;
            AstNode current = member;
            for (var parent = member.Parent; parent is not null; parent = parent.Parent)
            {
                if (parent is ParenthesizedExpression) { current = parent; continue; }
                if (parent is CastExpression cast && ReferenceEquals(cast.Expression, current))
                {
                    if (cast.Type is MemberType { Target: AstType dictionaryType } collectionType
                        && collectionType.MemberName is ("KeyCollection" or "ValueCollection")
                        && IsDictionaryType(dictionaryType))
                    {
                        var receiver = member.Target.Detach();
                        member.Target = new ParenthesizedExpression(new CastExpression((AstType)dictionaryType.Clone(), receiver));
                        repaired = true;
                        break;
                    }
                    current = cast;
                    continue;
                }
                break;
            }
            if (repaired) continue;
            // An alias cast in the same method proves the dictionary shape
            // more strongly than the member annotation, whose erased generic
            // instantiation can name a different dictionary entirely: the
            // receiver (or a local assigned once from it) is cast to exactly
            // one Dictionary<K,V> shape elsewhere, e.g. the indexer read in
            // the loop over these very keys. Two different shapes decline.
            var receiverId = member.Target as IdentifierExpression
                ?? (member.Target as ParenthesizedExpression)?.Expression as IdentifierExpression;
            if (receiverId is not null
                && AliasDictionaryType(member, receiverId.Identifier, ExpectedKeyType(member)) is { } aliasType)
            {
                var receiver = member.Target.Detach();
                member.Target = new ParenthesizedExpression(new CastExpression(
                    (AstType)aliasType.Clone(), receiver));
                continue;
            }
            // Otherwise the member's own resolve annotation names the
            // dictionary type the access was lifted from.
            var annotated = member.Annotation<MemberResolveResult>()?.Member?.DeclaringType;
            if (annotated is not null && IsDictionaryTypeName(annotated)
                && (ExpectedKeyType(member) is not { } expectedKey
                    || annotated.TypeArguments[0].Name == expectedKey
                    || annotated.TypeArguments[0].FullName == expectedKey))
            {
                var receiver = member.Target.Detach();
                member.Target = new ParenthesizedExpression(new CastExpression(
                    new TypeSystemAstBuilder().ConvertType(annotated), receiver));
            }
        }
    }

    private static bool IsDictionaryTypeName(IType type) =>
        type.Name == "Dictionary" && type.TypeArguments.Count == 2;

    // The cast around the member access names the key type the Keys/Values
    // collection is read as: (IEnumerable<K>)recv.Keys proves K.
    private static string? ExpectedKeyType(MemberReferenceExpression member)
    {
        AstNode current = member;
        for (var parent = member.Parent; parent is not null; parent = parent.Parent)
        {
            if (parent is ParenthesizedExpression) { current = parent; continue; }
            if (parent is CastExpression cast && ReferenceEquals(cast.Expression, current))
            {
                var type = cast.Type;
                var args = type switch
                {
                    SimpleType { TypeArguments.Count: 1 } simple => simple.TypeArguments,
                    MemberType { TypeArguments.Count: 1 } memberType => memberType.TypeArguments,
                    _ => null,
                };
                if (args is not null)
                    return args.First().ToString();
                current = cast;
                continue;
            }
            break;
        }
        return null;
    }

    private static AstType? AliasDictionaryType(
        MemberReferenceExpression member, string receiverName, string? expectedKeyType)
    {
        var owner = member.GetParent<MethodDeclaration>();
        if (owner?.Body is null) return null;
        var aliases = new HashSet<string>(StringComparer.Ordinal) { receiverName };
        AstWalk.ForEachNode(owner.Body, node =>
        {
            switch (node)
            {
                case VariableDeclarationStatement decl:
                    foreach (var variable in decl.Variables)
                        if (variable.Initializer is IdentifierExpression init
                            && aliases.Contains(init.Identifier))
                            aliases.Add(variable.Name);
                    break;
                case AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign
                    when assign.Left is IdentifierExpression left
                        && assign.Right is IdentifierExpression right
                        && aliases.Contains(right.Identifier):
                    aliases.Add(left.Identifier);
                    break;
            }
        });
        var shapes = new List<AstType>();
        AstWalk.ForEachNode(owner.Body, node =>
        {
            if (node is CastExpression cast && IsDictionaryType(cast.Type)
                && cast.Expression is IdentifierExpression id && aliases.Contains(id.Identifier)
                && !shapes.Any(s => s.ToString() == cast.Type.ToString()))
                shapes.Add(cast.Type);
        });
        if (shapes.Count == 1) return shapes[0];
        if (expectedKeyType is null) return null;
        var keyed = shapes.Where(shape =>
        {
            var args = shape switch
            {
                SimpleType { TypeArguments.Count: 2 } simple => simple.TypeArguments,
                MemberType { TypeArguments.Count: 2 } memberType => memberType.TypeArguments,
                _ => null,
            };
            return args is not null && args.First().ToString() == expectedKeyType;
        }).ToList();
        return keyed.Count == 1 ? keyed[0] : null;
    }

    /// <summary>
    /// A dictionary/local or return expression whose erased generic body moves between the two lifted
    /// collection shapes (<c>Dictionary&lt;K,V&gt;</c> and <c>List&lt;T&gt;</c>) does not bind implicitly
    /// (CS0029). An explicit object-mediated cast preserves the runtime identity the native code had.
    /// </summary>
    internal static void CastIncompatibleCollectionMismatches(SyntaxTree tree, ICompilation? compilation = null)
    {
        var scan = ScanNodes(tree);
        CastIncompatibleCollections(scan.Assignments, scan.Declarations, scan.Returns, scan.Invocations, scan.Creations, scan.Fields, compilation);
    }

    private static void CastIncompatibleCollections(
        List<AssignmentExpression> assignments,
        List<VariableDeclarationStatement> declarations,
        List<ReturnStatement> returns,
        List<InvocationExpression> invocations,
        List<ObjectCreateExpression> creations,
        List<FieldDeclaration> fields,
        ICompilation? compilation = null)
    {
        if (compilation is not null)
            AnnotateResolvedMethods(invocations, creations, compilation);
        foreach (var assign in assignments)
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var targetAst = TargetAstOf(assign.Left, assign);
            if (targetAst is null) continue;
            if (WrapErasedCollection(targetAst, assign.Right, assign) is { } wrapped)
                assign.Right = wrapped;
        }
        foreach (var vds in declarations)
        {
            foreach (var variable in vds.Variables)
            {
                if (variable.Initializer is null) continue;
                if (WrapErasedCollection(vds.Type, variable.Initializer, vds) is { } wrapped)
                    variable.Initializer = wrapped;
            }
        }
        foreach (var field in fields)
        {
            foreach (var variable in field.Variables)
            {
                if (variable.Initializer is null) continue;
                if (WrapErasedCollection(field.ReturnType, variable.Initializer, field) is { } wrapped)
                    variable.Initializer = wrapped;
            }
        }
        foreach (var ret in returns)
        {
            if (ret.Expression is null) continue;
            var owner = EnclosingReturnType(ret);
            if (owner is null) continue;
            if (WrapErasedCollection(owner, ret.Expression, ret) is { } wrapped)
                ret.Expression = wrapped;
        }
        foreach (var inv in invocations)
        {
            if (inv.Parent is null) continue;
            var method = (inv.Annotation<ICSharpCode.Decompiler.Semantics.InvocationResolveResult>()?.Member
                ?? inv.Target.Annotation<ICSharpCode.Decompiler.Semantics.MemberResolveResult>()?.Member
                ?? inv.Target.GetSymbol()) as IMethod;
            RepairArguments(method, inv.Arguments, inv);
        }
        foreach (var creation in creations)
        {
            if (creation.Parent is null) continue;
            var method = (creation.Annotation<ICSharpCode.Decompiler.Semantics.InvocationResolveResult>()?.Member
                ?? creation.GetSymbol()) as IMethod;
            RepairArguments(method, creation.Arguments, creation);
        }
    }

    // Reconstructed calls (inlined factories, restored receivers) carry no
    // resolve annotations, so the repairs above cannot see their parameter
    // or return types. Resolve them from the compilation instead: the
    // receiver's printed type name (or the created type's name) plus the
    // member name and argument count must name exactly one method in scope;
    // ambiguity declines and the call stays as printed.
    private static readonly ConditionalWeakTable<ICompilation, Dictionary<string, List<ITypeDefinition>>>
        TypesByName = new();

    private sealed record TreeScope(string Namespace, HashSet<string> Usings);

    private static readonly ConditionalWeakTable<AstNode, TreeScope> ScopeByRoot = new();

    private static readonly ConditionalWeakTable<ICompilation, ConcurrentDictionary<string, List<IMethod>>>
        CandidatesByKey = new();

    private static void AnnotateResolvedMethods(
        List<InvocationExpression> invocations, List<ObjectCreateExpression> creations,
        ICompilation compilation)
    {
        foreach (var inv in invocations)
        {
            if (inv.Parent is null) continue;
            // Only calls whose return value lands in a typed slot, or whose
            // arguments carry a named/cast shape the repair can rewrite,
            // need the fallback resolution.
            var relevant = inv.Parent is AssignmentExpression or VariableInitializer
                or ReturnStatement or CastExpression or ParenthesizedExpression
                || inv.Arguments.Any(a => a is NamedArgumentExpression or CastExpression);
            if (!relevant) continue;
            if (inv.Annotation<InvocationResolveResult>()?.Member is IMethod) continue;
            if (inv.Target.Annotation<MemberResolveResult>()?.Member is IMethod) continue;
            string? typeName;
            string memberName;
            switch (inv.Target)
            {
                case MemberReferenceExpression { Target: IdentifierExpression receiver } member:
                    memberName = member.MemberName;
                    typeName = receiver.Identifier.Length > 0
                        && char.IsLower(receiver.Identifier[0])
                        && DeclaredTypeAst(inv, receiver.Identifier) is { } declared
                        ? SimpleNameOf(declared)
                        : receiver.Identifier;
                    break;
                case MemberReferenceExpression { Target: TypeReferenceExpression typeRef } member:
                    memberName = member.MemberName;
                    typeName = SimpleNameOf(typeRef.Type);
                    break;
                case MemberReferenceExpression { Target: ThisReferenceExpression } member:
                    memberName = member.MemberName;
                    typeName = inv.GetParent<TypeDeclaration>()?.Name;
                    break;
                case IdentifierExpression bare:
                    memberName = bare.Identifier;
                    typeName = inv.GetParent<TypeDeclaration>()?.Name;
                    break;
                default:
                    continue;
            }
            if (typeName is null) continue;
            var candidates = CachedCandidates(compilation, typeName, memberName, inv, () =>
                LookupTypes(compilation, typeName, inv)
                    .SelectMany(t => t.GetMembers(m => m.Name == memberName).OfType<IMethod>())
                    .Where(m => m.Parameters.Count == inv.Arguments.Count
                        || m.Parameters.Count > inv.Arguments.Count
                            && m.Parameters.Skip(inv.Arguments.Count).All(p => p.IsOptional))
                    .Where(m => NamedLabelsMatch(m, inv.Arguments))
                    .DistinctBy(m => m.FullName + "("
                        + string.Join(",", m.Parameters.Select(p => p.Type.FullName)) + ")")
                    .ToList());
            if (PickCandidate(candidates, inv.Arguments, inv) is { } picked)
                inv.AddAnnotation(new InvocationResolveResult(null, picked));
        }
        foreach (var creation in creations)
        {
            if (creation.Parent is null) continue;
            if (creation.Annotation<InvocationResolveResult>()?.Member is IMethod) continue;
            if (SimpleNameOf(creation.Type) is not { } typeName) continue;
            var candidates = CachedCandidates(compilation, typeName, ".ctor", creation, () =>
                LookupTypes(compilation, typeName, creation)
                    .SelectMany(t => t.GetConstructors())
                    .Where(m => m.Parameters.Count == creation.Arguments.Count)
                    .Where(m => NamedLabelsMatch(m, creation.Arguments))
                    .DistinctBy(m => m.FullName + "("
                        + string.Join(",", m.Parameters.Select(p => p.Type.FullName)) + ")")
                    .ToList());
            if (PickCandidate(candidates, creation.Arguments, creation) is { } picked)
                creation.AddAnnotation(new InvocationResolveResult(null, picked));
        }
    }

    private static List<IMethod> CachedCandidates(
        ICompilation compilation, string typeName, string memberName, AstNode site,
        Func<List<IMethod>> build)
    {
        var arguments = site switch
        {
            InvocationExpression inv => inv.Arguments,
            ObjectCreateExpression creation => creation.Arguments,
            _ => null,
        };
        var labels = arguments is null ? ""
            : string.Join(",", arguments.OfType<NamedArgumentExpression>().Select(n => n.Name));
        var key = string.Join("|", typeName, memberName,
            arguments?.Count.ToString() ?? "", labels,
            site.GetParent<TypeDeclaration>()?.Name ?? "",
            site.GetParent<NamespaceDeclaration>()?.Name ?? "");
        return CandidatesByKey.GetValue(compilation,
            static _ => new ConcurrentDictionary<string, List<IMethod>>())
            .GetOrAdd(key, _ => build());
    }

    // Overloads sharing name and arity are separated by the printed
    // argument shapes (literal kinds, declared local types, cast types);
    // a candidate an argument contradicts is out. Remaining candidates
    // must agree on every parameter and return type, or decline.
    private static IMethod? PickCandidate(
        List<IMethod> candidates, AstNodeCollection<Expression> arguments, AstNode site)
    {
        if (candidates.Count == 0) return null;
        if (candidates.Count > 1)
        {
            var compatible = candidates.Where(m => ArgumentsCompatible(m, arguments, site)).ToList();
            if (compatible.Count > 0) candidates = compatible;
        }
        var first = candidates[0];
        var signature = first.ReturnType.FullName + "("
            + string.Join(",", first.Parameters.Select(p => p.Type.FullName)) + ")";
        return candidates.All(m => m.ReturnType.FullName + "("
                + string.Join(",", m.Parameters.Select(p => p.Type.FullName)) + ")" == signature)
            ? first
            : null;
    }

    private static bool ArgumentsCompatible(
        IMethod method, AstNodeCollection<Expression> arguments, AstNode site)
    {
        for (var i = 0; i < arguments.Count; i++)
        {
            var arg = arguments.ElementAt(i);
            var named = arg as NamedArgumentExpression;
            var inner = named?.Expression ?? arg;
            var parameter = named is not null
                ? method.Parameters.FirstOrDefault(p => p.Name == named.Name)
                : i < method.Parameters.Count ? method.Parameters[i] : null;
            if (parameter is null) return false;
            var paramName = parameter.Type.Name;
            var compatible = inner switch
            {
                PrimitiveExpression { Value: string } => paramName is "String" or "Object",
                PrimitiveExpression { Value: bool } => paramName is "Boolean" or "Object",
                PrimitiveExpression { Value: int or long } =>
                    paramName is "Int32" or "Int64" or "Single" or "Double" or "Object",
                NullReferenceExpression => parameter.Type.IsReferenceType == true
                    || parameter.Type.Kind is TypeKind.Interface or TypeKind.Class
                        or TypeKind.Delegate or TypeKind.Array,
                IdentifierExpression id when DeclaredTypeAst(site, id.Identifier) is { } declared =>
                    SimpleNameOf(declared) is { } declaredName
                        && (declaredName == paramName || paramName == "Object"),
                CastExpression cast => SimpleNameOf(cast.Type) is { } castName
                    && (castName == paramName || paramName == "Object"),
                _ => true,
            };
            if (!compatible) return false;
        }
        return true;
    }

    private static AstType? PrintedConstructorParameter(
        ObjectCreateExpression creation, string parameterName, int index)
    {
        if (SimpleNameOf(creation.Type) is not { } typeName) return null;
        AstNode root = creation;
        while (root.Parent is not null) root = root.Parent;
        foreach (var declaration in root.Descendants.OfType<TypeDeclaration>()
                     .Where(t => t.Name == typeName))
            foreach (var ctor in declaration.Members.OfType<ConstructorDeclaration>()
                         .Where(c => c.Parameters.Count == creation.Arguments.Count))
            {
                // A specialized annotation can lose parameter names
                // entirely; the position then names the printed parameter.
                var printed = string.IsNullOrEmpty(parameterName)
                    ? index < ctor.Parameters.Count ? ctor.Parameters.ElementAt(index) : null
                    : ctor.Parameters.FirstOrDefault(p => p.Name == parameterName);
                if (printed is not null) return printed.Type;
            }
        return null;
    }

    private static bool AstSpellsTypeParameter(AstType type) =>
        type.DescendantsAndSelf.OfType<SimpleType>().Any(simple =>
            simple.TypeArguments.Count == 0
            && simple.Identifier is { Length: >= 1 and <= 2 } identifier
            && char.IsUpper(identifier[0]));

    private static bool ContainsTypeParameter(IType type) => type switch
    {
        ITypeParameter => true,
        ParameterizedType parameterized => parameterized.TypeArguments.Any(ContainsTypeParameter),
        ArrayType array => ContainsTypeParameter(array.ElementType),
        PointerType pointer => ContainsTypeParameter(pointer.ElementType),
        ByReferenceType byReference => ContainsTypeParameter(byReference.ElementType),
        _ => false,
    };

    private static bool NamedLabelsMatch(IMethod method, AstNodeCollection<Expression> arguments) =>
        arguments.OfType<NamedArgumentExpression>()
            .All(named => method.Parameters.Any(p => p.Name == named.Name));

    private static string? SimpleNameOf(AstType? type) => type switch
    {
        SimpleType simple => simple.Identifier,
        MemberType member => member.MemberName,
        ComposedType composed => SimpleNameOf(composed.BaseType),
        _ => null,
    };

    private static List<ITypeDefinition> LookupTypes(
        ICompilation compilation, string simpleName, AstNode site)
    {
        var index = TypesByName.GetValue(compilation, static c =>
        {
            var map = new Dictionary<string, List<ITypeDefinition>>(StringComparer.Ordinal);
            void Add(ITypeDefinition definition)
            {
                if (!map.TryGetValue(definition.Name, out var list))
                    map[definition.Name] = list = [];
                list.Add(definition);
                foreach (var nested in definition.NestedTypes) Add(nested);
            }
            foreach (var module in c.Modules)
                foreach (var definition in module.TopLevelTypeDefinitions) Add(definition);
            return map;
        });
        if (!index.TryGetValue(simpleName, out var all)) return [];
        // A nested type of the enclosing declaration shadows any same-named
        // type elsewhere; otherwise the enclosing namespace and the file's
        // usings name the scope the printed name resolved in.
        var enclosingType = site.GetParent<TypeDeclaration>()?.Name;
        var nested = all.Where(t => t.DeclaringTypeDefinition?.Name == enclosingType).ToList();
        if (nested.Count > 0) return nested;
        AstNode root = site;
        while (root.Parent is not null) root = root.Parent;
        var scope = ScopeByRoot.GetValue(root, static r => new TreeScope(
            r.Descendants.OfType<NamespaceDeclaration>().FirstOrDefault()?.Name ?? "",
            r.Descendants.OfType<UsingDeclaration>()
                .Select(u => u.Namespace).ToHashSet(StringComparer.Ordinal)));
        var (enclosingNs, usings) = (scope.Namespace, scope.Usings);
        var inScope = all.Where(t => t.Namespace == enclosingNs
            || usings.Contains(t.Namespace)).ToList();
        return inScope.Count > 0 ? inScope : all;
    }

    private static void RepairArguments(IMethod? method, AstNodeCollection<Expression> arguments, AstNode site)
    {
        if (method is null || method.Parameters.Count != arguments.Count) return;
        for (var i = 0; i < arguments.Count; i++)
        {
            var arg = arguments.ElementAt(i);
            var named = arg as NamedArgumentExpression;
            var inner = named?.Expression ?? arg;
            if (inner is DirectionExpression) continue;
            // Named arguments may be reordered against the parameter
            // list; the label, not the position, names the parameter
            // this argument must bind against. An unknown label
            // declines rather than casting to a positional neighbour.
            var parameter = named is not null
                ? method.Parameters.FirstOrDefault(p => p.Name == named.Name)
                : method.Parameters[i];
            if (parameter is null) continue;
            var paramType = parameter.Type;
            // A specialized annotation can substitute the declaring type's
            // parameter into an erased object parameter
            // (Dictionary<string, T> for Dictionary<string, object>);
            // the definition's parameter is the printed declaration the
            // argument must bind against.
            // A specialized annotation can lose parameter names entirely;
            // the position then names the definition parameter.
            var definitionParameters = (method.MemberDefinition as IMethod)?.Parameters;
            var definitionParameter = string.IsNullOrEmpty(parameter.Name)
                ? definitionParameters is not null && i < definitionParameters.Count
                    ? definitionParameters[i] : null
                : definitionParameters?.FirstOrDefault(p => p.Name == parameter.Name);
            if (ContainsTypeParameter(paramType)
                && definitionParameter is not null
                && !ContainsTypeParameter(definitionParameter.Type))
                paramType = definitionParameter.Type;
            if (paramType.Kind == TypeKind.ByReference) continue;
            var targetAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(paramType);
            // The shared generic body can spell an erased object parameter
            // with the declaring type's parameter in the call reference
            // while the printed declaration keeps object; the printed
            // declaration is what the argument must bind against.
            if ((ContainsTypeParameter(paramType) || AstSpellsTypeParameter(targetAst))
                && site is ObjectCreateExpression creationSite
                && PrintedConstructorParameter(creationSite, parameter.Name, i) is { } printedParameter)
                targetAst = (AstType)printedParameter.Clone();
            if (WrapErasedCollection(targetAst, inner, site) is not { } wrapped) continue;
            if (named is not null) named.Expression = wrapped;
            else if (i < arguments.Count)
                // Wrapping detached the positional argument itself, so it
                // must be re-inserted at its index; ReplaceWith on the
                // detached node would silently drop the argument.
                arguments.InsertBefore(arguments.ElementAt(i), wrapped);
            else arguments.Add(wrapped);
        }
    }

    /// <summary>
    /// The object-mediated cast for an erased generic conversion: a
    /// different collection shape, or the same generic shape whose argument
    /// was erased to <c>object</c> on one side and kept as the type parameter
    /// on the other (<c>Dictionary&lt;string, T&gt;</c> against
    /// <c>Dictionary&lt;string, object&gt;</c>, and likewise any other
    /// generic type spelled with the same head on both sides). Neither
    /// converts implicitly (CS0029/CS1503); the runtime identity is the
    /// same object, so the explicit cast through <c>object</c> is exact.
    /// A native long placeholder
    /// (<c>Asm</c>/<c>CallNative</c>/<c>Reinterpret&lt;long&gt;</c>) assigned to a
    /// collection local is the pointer bits of that collection, spelled as a
    /// visible reinterpretation instead of a long-to-collection conversion.
    /// </summary>
    private static readonly ConditionalWeakTable<AstNode, Dictionary<string, AstType?>> FieldTypesByRoot = new();

    // A cast spelled with a type parameter the enclosing declaration does
    // not declare (the generic definition's parameter leaking into a
    // non-generic body through a specialized annotation) does not bind;
    // likewise a ref struct cannot pass through object at all. Both
    // decline and leave the printed shape untouched.
    private static bool CastTargetBinds(AstType targetAst, AstNode site)
    {
        var head = SimpleNameOf(targetAst);
        if (head is "Span" or "ReadOnlySpan") return false;
        var declared = new HashSet<string>(StringComparer.Ordinal);
        for (var anc = site.Parent; anc is not null; anc = anc.Parent)
        {
            if (anc is TypeDeclaration type)
                foreach (var parameter in type.TypeParameters) declared.Add(parameter.Name);
            if (anc is MethodDeclaration method)
                foreach (var parameter in method.TypeParameters) declared.Add(parameter.Name);
        }
        // A declaration in the same body already spelling this exact type
        // proves the parameter is in scope there (a generic class body
        // whose declaration the walk above did not reach).
        var spelled = site.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Body?
            .Descendants.OfType<VariableDeclarationStatement>()
            .Any(v => v.Type.ToString() == targetAst.ToString()) == true;
        return spelled || targetAst.DescendantsAndSelf.OfType<SimpleType>()
            .Where(simple => simple.TypeArguments.Count == 0
                && simple.Identifier is { Length: >= 1 and <= 2 } identifier
                && char.IsUpper(identifier[0]))
            .All(simple => simple.Identifier is { } name && declared.Contains(name)
                || simple.Annotation<TypeResolveResult>()?.Type?.Kind != TypeKind.TypeParameter
                    && !IsTypeParameterAst(simple));
    }

    private static Expression? WrapErasedCollection(AstType targetAst, Expression source, AstNode site)
    {
        if (!CastTargetBinds(targetAst, site)) return null;
        var targetKind = ShapeOfAst(targetAst);
        if (targetKind == CollectionShape.None
            && targetAst is not (SimpleType { TypeArguments.Count: > 0 } or MemberType { TypeArguments.Count: > 0 }))
            return null;
        if (targetKind is CollectionShape.List or CollectionShape.Dictionary
            && IsNativeLongPlaceholder(source))
            return NativeIntrinsicsAst.Reinterpret(targetAst.Clone(), source.Detach());
        var sourceAst = SourceAstOf(source, site);
        if (sourceAst is not null && IsErasedGenericMismatch(targetAst, sourceAst,
                allowConcreteMismatch: UnwrapParens(source) is InvocationExpression))
            return ObjectMediatedCast(targetAst, source);
        if (targetKind is not (CollectionShape.List or CollectionShape.Dictionary)) return null;
        var sourceKind = ExpressionShape(source, site);
        if (sourceKind is not (CollectionShape.List or CollectionShape.Dictionary)) return null;
        if (sourceKind != targetKind)
            return ObjectMediatedCast(targetAst, source);
        return null;
    }

    private static bool IsNativeLongPlaceholder(Expression source)
    {
        source = UnwrapParens(source);
        if (source is not InvocationExpression
            { Target: MemberReferenceExpression { MemberName: var name } member }) return false;
        if (!NativeIntrinsicsAst.IsTarget(member.Target)) return false;
        return name is "Asm" or "CallNative"
            || name == "Reinterpret" && member.TypeArguments.Count == 1
                && member.TypeArguments.Single() is PrimitiveType { Keyword: "long" or "ulong" or "nint" or "nuint" };
    }

    private static bool IsErasedGenericMismatch(AstType target, AstType source,
        bool allowConcreteMismatch = false)
    {
        var (targetName, targetArgs) = GenericShape(target);
        var (sourceName, sourceArgs) = GenericShape(source);
        if (targetName is null || targetName != sourceName
            || targetArgs.Count == 0 || targetArgs.Count != sourceArgs.Count)
            return false;
        // Same member name in different namespaces is a different type:
        // the heads must agree, allowing one side to be the unqualified
        // spelling of the other's qualified name.
        var targetHead = GenericHead(target);
        var sourceHead = GenericHead(source);
        if (targetHead != sourceHead
            && targetHead != targetName && sourceHead != sourceName)
            return false;
        var erased = false;
        for (var i = 0; i < targetArgs.Count; i++)
        {
            var t = targetArgs[i].ToString();
            var s = sourceArgs[i].ToString();
            if (t == s) continue;
            var objectVsParameter =
                t is "object" or "System.Object" && IsTypeParameterAst(sourceArgs[i])
                || s is "object" or "System.Object" && IsTypeParameterAst(targetArgs[i]);
            // An invocation's printed return instantiation can be the
            // erased wrapper's (a List<object> helper standing in for the
            // List<int> instantiation the native call targeted); the
            // target slot's type is metadata-proven and the object
            // identity is the same, so the cast restores the conversion
            // the lift dropped. A plain local of a concrete different
            // instantiation stays bare: that shape is a merged slot,
            // not an erased call.
            if (!objectVsParameter && !allowConcreteMismatch) return false;
            erased = true;
        }
        return erased;
    }

    private static bool IsTypeParameterAst(AstType type) =>
        type.Annotation<TypeResolveResult>()?.Type?.Kind == TypeKind.TypeParameter
        || type is SimpleType { TypeArguments.Count: 0 } simple
            && simple.Identifier is { Length: >= 1 and <= 2 } identifier
            && char.IsUpper(identifier[0]);

    private static (string? Name, List<AstType> Args) GenericShape(AstType type) => type switch
    {
        SimpleType simple => (simple.Identifier, simple.TypeArguments.ToList()),
        MemberType member => (member.MemberName, member.TypeArguments.ToList()),
        _ => (null, []),
    };

    /// <summary>The qualified head of a generic type with type arguments
    /// stripped (<c>Ns.Outer.Inner</c>), for the same-type check above.</summary>
    private static string? GenericHead(AstType type) => type switch
    {
        SimpleType simple => simple.Identifier,
        MemberType member => GenericHead(member.Target) is { } head
            ? $"{head}.{member.MemberName}"
            : member.MemberName,
        PrimitiveType primitive => primitive.Keyword,
        _ => null,
    };

    private static AstType? TargetAstOf(Expression left, AstNode site)
    {
        left = UnwrapParens(left);
        if (left is IdentifierExpression id)
            return DeclaredTypeAst(site, id.Identifier)
                ?? PrintedFieldTypeAst(site, id.Identifier)
                ?? AnnotationAst(left);
        // The printed field declaration is what the assignment must bind
        // against; its erased generic argument can differ from the
        // annotation's un-erased one.
        if (left is MemberReferenceExpression member)
            return PrintedFieldTypeAst(site, member.MemberName) ?? AnnotationAst(left);
        return AnnotationAst(left);
    }

    private static AstType? SourceAstOf(Expression source, AstNode site)
    {
        source = UnwrapParens(source);
        if (source is CastExpression cast) return cast.Type;
        if (source is IdentifierExpression id)
            return DeclaredTypeAst(site, id.Identifier)
                ?? PrintedFieldTypeAst(site, id.Identifier)
                ?? AnnotationAst(source);
        if (source is ObjectCreateExpression create) return create.Type;
        if (source is MemberReferenceExpression member)
            return PrintedFieldTypeAst(site, member.MemberName)
                ?? MemberTypeAst(member)
                ?? AnnotationAst(source);
        if (source is InvocationExpression invocation)
            return InvocationReturnAst(invocation) ?? AnnotationAst(source);
        // `cond ? typed : null` (or the mirror) has the non-null branch's
        // type; wrapping the whole conditional is then exact. With two
        // non-null branches the conditional's own typing is unproven, so
        // decline rather than cast around a possible CS0173.
        if (source is ConditionalExpression conditional)
        {
            var trueBranch = UnwrapParens(conditional.TrueExpression);
            var falseBranch = UnwrapParens(conditional.FalseExpression);
            if (trueBranch is NullReferenceExpression) return SourceAstOf(falseBranch, site);
            if (falseBranch is NullReferenceExpression) return SourceAstOf(trueBranch, site);
            return null;
        }
        return AnnotationAst(source);
    }

    private static AstType? MemberTypeAst(MemberReferenceExpression member)
    {
        var symbol = member.Annotation<MemberResolveResult>()?.Member ?? member.GetSymbol();
        var type = symbol switch
        {
            IField field => field.ReturnType,
            IProperty property => property.ReturnType,
            _ => null,
        };
        return type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }
            ? new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(type)
            : null;
    }

    private static AstType? InvocationReturnAst(InvocationExpression invocation)
    {
        var method = (invocation.Annotation<InvocationResolveResult>()?.Member
            ?? invocation.Target.Annotation<MemberResolveResult>()?.Member
            ?? invocation.Target.GetSymbol()) as IMethod;
        var type = method?.ReturnType;
        return type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter or TypeKind.Void) }
            ? new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(type)
            : null;
    }

    private static AstType? PrintedFieldTypeAst(AstNode site, string name)
    {
        AstNode root = site;
        while (root.Parent is not null) root = root.Parent;
        var map = FieldTypesByRoot.GetValue(root, static r =>
        {
            var result = new Dictionary<string, AstType?>(StringComparer.Ordinal);
            var seenTypeText = new Dictionary<string, string>(StringComparer.Ordinal);
            foreach (var field in r.Descendants.OfType<FieldDeclaration>())
            {
                var typeText = field.ReturnType.ToString();
                foreach (var variable in field.Variables)
                {
                    if (!seenTypeText.TryGetValue(variable.Name, out var existingText))
                    {
                        seenTypeText[variable.Name] = typeText;
                        result[variable.Name] = field.ReturnType;
                    }
                    else if (existingText != typeText)
                    {
                        result[variable.Name] = null;
                    }
                }
            }
            return result;
        });
        return map.GetValueOrDefault(name);
    }

    private static AstType? AnnotationAst(Expression expression)
    {
        var type = expression.Annotation<ResolveResult>()?.Type
            ?? expression.Annotation<LocalResolveResult>()?.Type;
        if (type is ByReferenceType byRef) type = byRef.ElementType;
        return type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }
            ? new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(type)
            : null;
    }

    private enum CollectionShape { None, List, Dictionary }

    /// <summary>
    /// A narrow integral local assigned a <c>long</c>/<c>ulong</c> value (native intrinsic result, long local or
    /// long literal) does not bind implicitly (CS0266). The lifted arithmetic kept the 64-bit width; an explicit
    /// cast spells the native truncation where the assignment already had to convert.
    /// </summary>
    internal static void CastNarrowIntegralAssignments(SyntaxTree tree)
    {
        var scan = ScanIntegralNodes(tree);
        foreach (var assign in scan.Assignments)
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (UnwrapParens(assign.Left) is not IdentifierExpression leftId) continue;
            if (NarrowLeftKeyword(assign.Left, leftId.Identifier) is not { } narrow) continue;
            if (WideRightKeyword(assign.Right, assign) is not { } wide) continue;
            assign.Right = NarrowCast(narrow, wide, assign.Right);
        }
        foreach (var vds in scan.Declarations)
        {
            foreach (var variable in vds.Variables)
            {
                if (variable.Initializer is null) continue;
                var narrow = PrimitiveKeyword(vds.Type) is { } kw && IsNarrowIntegral(kw) ? kw : null;
                if (narrow is null && vds.Type.Annotation<TypeResolveResult>()?.Type is { } leftType)
                    narrow = NarrowIntegral(leftType);
                if (narrow is null) continue;
                if (WideRightKeyword(variable.Initializer, vds) is not { } wide) continue;
                variable.Initializer = NarrowCast(narrow, wide, variable.Initializer);
            }
        }

    }

    internal static void RepairErasedGenericInference(IEnumerable<InvocationExpression> invocations)
    {
        foreach (var inv in invocations)
        {
            if (inv.Parent is null || inv.Arguments.Count < 2) continue;
            if (inv.Target is not MemberReferenceExpression target) continue;
            if (target.TypeArguments.Count > 1
                || target.TypeArguments.Count == 1 && target.TypeArguments.First().ToString() is not ("object" or "System.Object")) continue;
            var erased = -1;
            Expression? inner = null;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                var arg = UnwrapParens(inv.Arguments.ElementAt(i));
                if (arg is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: var castInner }
                    && UnwrapParens(castInner) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" or "Reinterpret" } })
                {
                    erased = i;
                    inner = castInner;
                    break;
                }
            }
            if (erased < 0 || inner is null) continue;
            AstType? candidate = null;
            var erasedArg = inv.Arguments.ElementAt(erased);
            for (var i = 0; i < inv.Arguments.Count && candidate is null; i++)
            {
                if (i == erased) continue;
                var arg = UnwrapParens(inv.Arguments.ElementAt(i));
                if (arg is not CastExpression cast) continue;
                var castType = cast.Type is ComposedType composed ? composed.BaseType : cast.Type;
                var typeArg = castType switch
                {
                    SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.FirstOrDefault()?.Clone(),
                    MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.FirstOrDefault()?.Clone(),
                    _ => null,
                };
                if (typeArg is null || typeArg.ToString() is "object" or "System.Object") continue;
                candidate = typeArg;
            }
            if (candidate is null) continue;
            erasedArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(candidate.Clone(), inner.Detach()));
        }
    }

    private static bool IsDictionaryType(AstType type) => type switch
    {
        SimpleType simple => simple.Identifier == "Dictionary" && simple.TypeArguments.Count == 2,
        MemberType member => member.MemberName == "Dictionary" && member.TypeArguments.Count == 2,
        _ => false,
    };

    private static Expression ObjectMediatedCast(AstType target, Expression source)
    {
        var value = source.Detach();
        // A conditional (or other low-precedence) source must stay
        // parenthesized inside the object cast, or the cast binds to its
        // first operand when printed: `(object)flag ? a : null`.
        if (value is ConditionalExpression or BinaryOperatorExpression
            or AssignmentExpression or LambdaExpression or AnonymousMethodExpression)
            value = new ParenthesizedExpression(value);
        return new CastExpression(target.Clone(),
            new ParenthesizedExpression(new CastExpression(new PrimitiveType("object"), value)));
    }

    private static AstType? DeclaredTypeAst(AstNode site, string name)
    {
        for (var anc = site.Parent; anc is not null; anc = anc.Parent)
        {
            switch (anc)
            {
                case BlockStatement block:
                    foreach (var statement in block.Statements)
                    {
                        if (statement is not VariableDeclarationStatement declaration) continue;
                        if (declaration.Variables.Any(v => v.Name == name)) return declaration.Type;
                    }
                    break;
                case MethodDeclaration method:
                    return method.Parameters.FirstOrDefault(p => p.Name == name)?.Type;
                case ConstructorDeclaration ctor:
                    return ctor.Parameters.FirstOrDefault(p => p.Name == name)?.Type;
                case LambdaExpression lambda:
                    if (lambda.Parameters.FirstOrDefault(p => p.Name == name) is { } lp) return lp.Type;
                    break;
                case AnonymousMethodExpression anon:
                    if (anon.Parameters.FirstOrDefault(p => p.Name == name) is { } amp) return amp.Type;
                    break;
                case TypeDeclaration:
                    return null;
            }
        }
        return null;
    }

    private static AstType? EnclosingReturnType(ReturnStatement ret)
    {
        for (var anc = ret.Parent; anc is not null; anc = anc.Parent)
        {
            switch (anc)
            {
                case MethodDeclaration method: return method.ReturnType;
                case PropertyDeclaration property: return property.ReturnType;
                case Accessor { Parent: PropertyDeclaration parent }: return parent.ReturnType;
                // A lambda/anonymous/local-function return belongs to its own target, not the
                // enclosing member's return type.
                case LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement:
                case TypeDeclaration:
                    return null;
            }
        }
        return null;
    }

    private static CollectionShape ExpressionShape(Expression expr, AstNode site)
    {
        var annotationType = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
        if (annotationType is not null)
        {
            var kind = ShapeOf(annotationType);
            if (kind != CollectionShape.None) return kind;
        }
        expr = UnwrapParens(expr);
        if (expr is IdentifierExpression id)
            return ShapeOfAst(DeclaredTypeAst(site, id.Identifier));
        if (expr is CastExpression cast)
            return ShapeOfAst(cast.Type);
        if (expr is ObjectCreateExpression create)
            return ShapeOfAst(create.Type);
        return CollectionShape.None;
    }

    private static CollectionShape ShapeOf(IType type)
    {
        if (type.Namespace == "System.Collections.Generic")
        {
            var def = type.Name;
            if (def == "List" || def.StartsWith("List`", StringComparison.Ordinal)) return CollectionShape.List;
            if (def == "Dictionary" || def.StartsWith("Dictionary`", StringComparison.Ordinal)) return CollectionShape.Dictionary;
        }
        return CollectionShape.None;
    }

    private static CollectionShape ShapeOfAst(AstType? type)
    {
        var (name, genericArgs) = type switch
        {
            SimpleType simple => (simple.Identifier, simple.TypeArguments.Count),
            MemberType member => (member.MemberName, member.TypeArguments.Count),
            _ => (null, 0),
        };
        if (genericArgs == 0) return CollectionShape.None;
        if (name == "List") return CollectionShape.List;
        if (name == "Dictionary") return CollectionShape.Dictionary;
        return CollectionShape.None;
    }

    private static Expression NarrowCast(string narrow, string wide, Expression right)
    {
        var operand = right.Clone();
        Expression cast = new CastExpression(new PrimitiveType(narrow), operand);
        if (operand is PrimitiveExpression { Value: long lv } && !FitsNarrow(narrow, lv)
            || operand is PrimitiveExpression { Value: ulong uv } && !FitsNarrowUnsigned(narrow, uv))
            cast = new UncheckedExpression(cast);
        return cast;
    }

    private static bool FitsNarrow(string keyword, long value) => keyword switch
    {
        "int" => value is >= int.MinValue and <= int.MaxValue,
        "uint" => value is >= 0 and <= uint.MaxValue,
        "short" => value is >= short.MinValue and <= short.MaxValue,
        "ushort" => value is >= 0 and <= ushort.MaxValue,
        "sbyte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
        "byte" => value is >= 0 and <= byte.MaxValue,
        "char" => value is >= char.MinValue and <= char.MaxValue,
        _ => true,
    };

    private static bool FitsNarrowUnsigned(string keyword, ulong value) => keyword switch
    {
        "int" => value <= (ulong)int.MaxValue,
        "uint" => value <= uint.MaxValue,
        "short" => value <= (ulong)short.MaxValue,
        "ushort" => value <= ushort.MaxValue,
        "sbyte" => value <= (ulong)sbyte.MaxValue,
        "byte" => value <= byte.MaxValue,
        "char" => value <= char.MaxValue,
        _ => true,
    };

    private static string? NarrowLeftKeyword(Expression left, string name)
    {
        var type = left.Annotation<ResolveResult>()?.Type ?? left.Annotation<LocalResolveResult>()?.Type;
        if (type is not null && NarrowIntegral(type) is { } fromType) return fromType;
        // A stale annotation (for example a wide native type on a node whose emitted declaration
        // is int) must not mask the declared narrow local the C# compiler will bind.
        return DeclaredKeyword(left, name) is { } declared && IsNarrowIntegral(declared) ? declared : null;
    }

    private static string? WideRightKeyword(Expression right, AstNode site)
    {
        right = UnwrapParens(right);
        if (right is UncheckedExpression ue) right = UnwrapParens(ue.Expression);
        if (right is CastExpression ce)
        {
            if (PrimitiveKeyword(ce.Type) is { } castKw && castKw is "long" or "ulong") return castKw;
            return null;
        }
        var type = right.Annotation<ResolveResult>()?.Type ?? right.Annotation<LocalResolveResult>()?.Type;
        if (type is not null)
        {
            if (type.IsKnownType(KnownTypeCode.Int64)) return "long";
            if (type.IsKnownType(KnownTypeCode.UInt64)) return "ulong";
        }
        switch (right)
        {
            case PrimitiveExpression { Value: long }: return "long";
            case PrimitiveExpression { Value: ulong }: return "ulong";
            case IdentifierExpression id:
            {
                var declared = DeclaredKeyword(right, id.Identifier);
                return declared is "long" or "ulong" ? declared : null;
            }
            case InvocationExpression { Target: MemberReferenceExpression mr }:
                if (mr.MemberName is "CallNative" or "Asm") return "long";
                if (mr.MemberName is "Reinterpret" && mr.TypeArguments.Count == 1
                    && PrimitiveKeyword(mr.TypeArguments.First()) is { } kw && kw is "long" or "ulong")
                    return kw;
                break;
        }
        return null;
    }

    private static string? DeclaredKeyword(AstNode site, string name)
    {
        for (var anc = site.Parent; anc is not null; anc = anc.Parent)
        {
            switch (anc)
            {
                case BlockStatement block:
                    foreach (var statement in block.Statements)
                    {
                        if (statement is not VariableDeclarationStatement declaration) continue;
                        if (declaration.Variables.Any(v => v.Name == name))
                            return PrimitiveKeyword(declaration.Type);
                    }
                    break;
                case MethodDeclaration method:
                    return method.Parameters.FirstOrDefault(p => p.Name == name) is { } mp
                        ? PrimitiveKeyword(mp.Type) : null;
                case ConstructorDeclaration ctor:
                    return ctor.Parameters.FirstOrDefault(p => p.Name == name) is { } cp
                        ? PrimitiveKeyword(cp.Type) : null;
                case LambdaExpression lambda:
                    if (lambda.Parameters.FirstOrDefault(p => p.Name == name) is { } lp)
                        return PrimitiveKeyword(lp.Type);
                    break;
                case AnonymousMethodExpression anon:
                    if (anon.Parameters.FirstOrDefault(p => p.Name == name) is { } amp)
                        return PrimitiveKeyword(amp.Type);
                    break;
                case TypeDeclaration:
                    return null;
            }
        }
        return null;
    }

    private static string? PrimitiveKeyword(AstType? type) => type switch
    {
        PrimitiveType p => p.Keyword,
        SimpleType { Identifier: var id } when IsNarrowOrWide(id) => id,
        _ => null,
    };

    private static bool IsNarrowOrWide(string? keyword) => keyword is
        "int" or "uint" or "short" or "ushort" or "sbyte" or "byte" or "char" or "long" or "ulong";

    private static bool IsNarrowIntegral(string? keyword) => keyword is
        "int" or "uint" or "short" or "ushort" or "sbyte" or "byte" or "char";

    private static string? NarrowIntegral(IType type) =>
        type.IsKnownType(KnownTypeCode.Int32) ? "int"
        : type.IsKnownType(KnownTypeCode.UInt32) ? "uint"
        : type.IsKnownType(KnownTypeCode.Int16) ? "short"
        : type.IsKnownType(KnownTypeCode.UInt16) ? "ushort"
        : type.IsKnownType(KnownTypeCode.SByte) ? "sbyte"
        : type.IsKnownType(KnownTypeCode.Byte) ? "byte"
        : type.IsKnownType(KnownTypeCode.Char) ? "char"
        : null;

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? UnwrapParens(Expression? e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;
}
