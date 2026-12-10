using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// IL2CPP shares one native body between every reference-type instantiation of a generic type or method, so lifted IL
/// frequently names an instantiation filled with <c>System.Object</c> where the IL2CPP source used a concrete type.
/// Such instantiations fail constraint checks (CS0311) and inherited protected access (CS1540). This pass recovers the
/// concrete type arguments from the two places the real ones survive:
/// <list type="bullet">
/// <item>the enclosing type's own instantiation of the same generic definition (self-typed state machines, base types),</item>
/// <item><c>Unsafe.As&lt;Real&lt;A&gt;, Shared&lt;object&gt;&gt;(ref value)</c> at generic call sites (shared method arguments).</item>
/// </list>
/// </summary>
public static class SharedGenericRecovery
{
    public static void Apply(SyntaxTree tree)
    {
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
            if (td.Parent is not TypeDeclaration)
                VisitType(td);
        RewriteSharedCallSites(tree);
        RecoverConstrainedInstantiations(tree);
        SplitCoarseTypeArguments(tree);
    }

    /// <summary>
    /// A call site can also carry a type argument that is *too coarse*: the whole argument type where the callee's shape
    /// expects the type parameter one level in. <c>Import&lt;T&gt;(out List&lt;T&gt;)</c> called as
    /// <c>Import&lt;List&lt;AchievementPacket&gt;&gt;(out …)</c> would need a <c>List&lt;List&lt;AchievementPacket&gt;&gt;</c>
    /// parameter (CS0311). The callee's parameter type says where the type parameter sits, so the type argument is split
    /// through that shape: <c>List&lt;T&gt;</c> against <c>List&lt;AchievementPacket&gt;</c> gives <c>AchievementPacket</c>.
    /// Only a structural match down to the type parameter is rewritten, so a correct type argument never changes.
    /// </summary>
    private static void SplitCoarseTypeArguments(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: > 0 } mr) continue;
            if (inv.Annotation<InvocationResolveResult>()?.Member is not IMethod resolved) continue;
            var definition = resolved.MemberDefinition as IMethod ?? resolved;
            if (definition.TypeParameters.Count != mr.TypeArguments.Count) continue;

            for (var i = 0; i < definition.TypeParameters.Count; i++)
            {
                var current = mr.TypeArguments.ElementAt(i);
                AstType? solved = null;
                for (var p = 0; p < definition.Parameters.Count && p < inv.Arguments.Count; p++)
                {
                    if (SolveFromParameterType(definition.Parameters[p].Type, current, definition, i) is not { } candidate) continue;
                    if (solved is not null && solved.ToString() != candidate.ToString()) { solved = null; break; }
                    solved = candidate;
                }
                if (solved is null || solved.ToString() == current.ToString()) continue;
                current.ReplaceWith(solved);
            }
        }
    }

    /// <summary>
    /// Walks a callee parameter type and the current type argument in parallel and returns the sub-term of the type
    /// argument that sits where <paramref name="index"/>'s type parameter sits, or null when the shapes differ.
    /// </summary>
    private static AstType? SolveFromParameterType(IType parameter, AstType candidate, IMethod definition, int index)
    {
        while (parameter is ByReferenceType byRef) parameter = byRef.ElementType;
        if (parameter is ITypeParameter { Owner: IMethod } tp)
        {
            if (!definition.TypeParameters.Any(d => d.Name == tp.Name && definition.TypeParameters[index].Name == tp.Name)) return null;
            return candidate;
        }

        var args = candidate switch
        {
            MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments,
            SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments,
            _ => null,
        };
        if (args is null || args.Count != parameter.TypeArguments.Count) return null;
        for (var i = 0; i < args.Count; i++)
            if (SolveFromParameterType(parameter.TypeArguments[i], args.ElementAt(i), definition, index) is { } solved)
                return solved;
        return null;
    }

    /// <summary>
    /// A shared body also names instantiations that no scope in the file can supply — <c>ResourceManagerCore&lt;object&gt;
    /// .ExtensionName</c>, a static member of a constrained generic type. C# rejects <c>object</c> there (CS0311), so the
    /// instantiation is rebuilt from the definition's own constraints: that instantiation is the one the constraint
    /// guarantees exists, and it carries the same (static, erased) member.
    /// </summary>
    private static void RecoverConstrainedInstantiations(SyntaxTree tree)
    {
        TypeSystemAstBuilder? builder = null;
        foreach (var node in AstWalk.Collect<AstType>(tree))
        {
            AstNodeCollection<AstType> args;
            switch (node)
            {
                case MemberType { TypeArguments.Count: > 0 } mt: args = mt.TypeArguments; break;
                case SimpleType { TypeArguments.Count: > 0 } st: args = st.TypeArguments; break;
                default: continue;
            }
            if (!IsAllObject(args)) continue;
            var def = node.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            if (def is null || def.TypeParameters.Count != args.Count) continue;
            // Only compiler-generated instantiations (state machines, display classes) are the enclosing method's own
            // parameter one level down; an ordinary List<object> cast in the same body is a real object instantiation.
            if (IsCompilerGeneratedType(def.Name) && EnclosingMethodTypeArguments(node, args.Count) is { } enclosing)
            {
                for (var i = 0; i < args.Count; i++)
                    args.ElementAt(i).ReplaceWith(enclosing[i].Clone());
                continue;
            }
            Recover(args, def.TypeParameters, ref builder);
        }

        // The same erasure reaches generic method calls: AddComponent<object>() cannot satisfy AddComponent<T>'s
        // constraint either.
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: > 0 } mr || !IsAllObject(mr.TypeArguments)) continue;
            if (inv.Annotation<InvocationResolveResult>()?.Member is not IMethod method) continue;
            if (method.MemberDefinition is IMethod definition && definition.TypeParameters.Count != mr.TypeArguments.Count) continue;
            if (DropInferableTypeArguments(inv, mr, method)) continue;
            Recover(mr.TypeArguments, method.TypeParameters, ref builder);
        }
    }

    /// <summary>
    /// An erased <c>object</c> type argument on a call is this pass's own guess, not a fact from metadata: the shared
    /// body lost the instantiation. Guessing the constraint bound is wrong whenever the real argument is *narrower* than
    /// the parameter's declared shape — <c>Export&lt;T&gt;(List&lt;T&gt;)</c> called with a <c>List&lt;AchievementPacket&gt;</c>
    /// is <c>Export&lt;AchievementPacket&gt;</c>, not <c>Export&lt;PacketBase&gt;</c> (CS1503/CS0311). The arguments carry the
    /// instantiation, and C#'s own inference reads them better than any bound this pass can name, so the argument list is
    /// dropped and inference decides. Only calls whose parameter list actually feeds a type parameter qualify; a call like
    /// <c>AddComponent&lt;object&gt;()</c> has nothing to infer from and keeps the constraint bound.
    /// </summary>
    private static bool DropInferableTypeArguments(InvocationExpression inv, MemberReferenceExpression mr, IMethod method)
    {
        // The resolve result is the *instantiated* method (parameters already filled with the erased object), so the
        // parameter shapes are read from the generic definition.
        if (method.MemberDefinition is IMethod definition) method = definition;
        var inferred = false;
        for (var i = 0; i < method.Parameters.Count && i < inv.Arguments.Count; i++)
        {
            if (!MentionsTypeParameter(method.Parameters[i].Type, method)) continue;
            inferred = true;
            break;
        }
        if (!inferred) return false;

        foreach (var typeArg in mr.TypeArguments.ToList()) typeArg.Remove();
        return true;
    }

    /// <summary>True when <paramref name="type"/> mentions one of <paramref name="method"/>'s own type parameters.</summary>
    private static bool MentionsTypeParameter(IType type, IMethod method)
    {
        // The resolved method instance and the parameter's type-parameter owner can be different objects, so the type
        // parameter is identified by its name within the method rather than by reference.
        if (type is ITypeParameter { Owner: IMethod } tp)
            return method.TypeParameters.Any(p => p.Name == tp.Name);
        foreach (var arg in type.TypeArguments)
            if (MentionsTypeParameter(arg, method)) return true;
        return false;
    }

    /// <summary>
    /// An erased instantiation inside a generic method is usually that method's own type parameter one level down:
    /// <c>new _Foo_d__16&lt;object&gt;()</c> inside <c>Foo&lt;T&gt;</c> is <c>_Foo_d__16&lt;T&gt;</c>. The constraint bound is
    /// narrower than that and manufactures CS0311/CS0266 against the real instantiation, so the enclosing parameter
    /// wins whenever the shapes line up. A genuine <c>Foo&lt;object&gt;</c> cannot be what the source wrote when
    /// <c>Foo</c>'s parameter is constrained to a non-object type (that is the only case <see cref="Recover"/> acts on).
    /// </summary>
    private static List<AstType>? EnclosingMethodTypeArguments(AstNode node, int arity)
    {
        for (var p = node.Parent; p is not null; p = p.Parent)
        {
            if (p is MethodDeclaration md && md.TypeParameters.Count == arity && md.TypeParameters.All(tp => IsTypedParameter(md, tp)))
                return md.TypeParameters.Select(tp => (AstType)new SimpleType(tp.Name)).ToList();
            if (p is TypeDeclaration) return null;   // a type's own parameter is not what this erased slot came from
        }
        return null;
    }

    // Constraints belong to the declaring type or method, not to the type parameter node.
    private static bool IsCompilerGeneratedType(string name) =>
        name.StartsWith('_') || name.StartsWith('<');

    private static bool IsTypedParameter(MethodDeclaration method, TypeParameterDeclaration tp) =>
        method.Constraints.Any(c => c.TypeParameter.Identifier == tp.Name && c.BaseTypes.Any(t => !IsObject(t)));

    /// <summary>Replaces every erased <c>object</c> argument with its type parameter's constraint, when it has one.</summary>
    private static void Recover(AstNodeCollection<AstType> args, IReadOnlyList<ITypeParameter> typeParameters, ref TypeSystemAstBuilder? builder)
    {
        for (var i = 0; i < args.Count; i++)
        {
            var constraint = typeParameters[i].DirectBaseTypes
                .FirstOrDefault(b => !b.IsKnownType(KnownTypeCode.Object));
            if (constraint is null) continue;
            builder ??= new TypeSystemAstBuilder();
            args.ElementAt(i).ReplaceWith(builder.ConvertType(constraint));
        }
    }

    private static void VisitType(TypeDeclaration td)
    {
        var scope = BuildScope(td);
        foreach (var child in td.Children)
        {
            if (child is TypeDeclaration nested)
            {
                VisitType(nested);
                continue;
            }
            Walk(child, scope);
        }
    }

    /// <summary>Generic definition name → the enclosing declaration's (or base type's) type arguments.</summary>
    private static Dictionary<string, List<AstType>>? BuildScope(TypeDeclaration td)
    {
        List<AstType>? own = null;
        if (td.TypeParameters.Count > 0)
        {
            own = new List<AstType>(td.TypeParameters.Count);
            foreach (var tp in td.TypeParameters) own.Add(new SimpleType(tp.Name));
        }

        Dictionary<string, List<AstType>>? scope = null;
        foreach (var bt in td.BaseTypes)
        {
            if (bt is not MemberType { TypeArguments.Count: > 0 } mt) continue;
            if (IsAllObject(mt.TypeArguments) && own is null) continue;   // shared base: nothing to recover from
            scope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
            scope[mt.MemberName] = new List<AstType>(mt.TypeArguments);
        }
        if (own is not null)
        {
            scope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
            scope[td.Name] = own;
        }
        return scope;
    }

    private static void Walk(AstNode node, Dictionary<string, List<AstType>>? scope)
    {
        // A generic instantiation is a SimpleType when unqualified (nested CompilerGenerated names print unqualified
        // inside their owner) and a MemberType when qualified; both carry the type arguments a shared body lost.
        if (scope is not null && node is AstType type
            && type is MemberType { TypeArguments.Count: > 0 } or SimpleType { TypeArguments.Count: > 0 })
        {
            var (name, typeArgs) = type is MemberType mt
                ? (mt.MemberName, mt.TypeArguments)
                : (((SimpleType)type).Identifier, ((SimpleType)type).TypeArguments);
            if (IsAllObject(typeArgs) && scope.TryGetValue(name, out var args) && args.Count == typeArgs.Count)
            {
                for (var i = 0; i < args.Count; i++)
                    typeArgs.ElementAt(i).ReplaceWith(args[i].Clone());
            }
        }

        foreach (var child in node.Children)
            Walk(child, scope);
    }

    private static bool IsAllObject(AstNodeCollection<AstType> args)
    {
        if (args.Count == 0) return false;
        foreach (var a in args)
            if (!IsObject(a)) return false;
        return true;
    }

    // The AstBuilder writes System.Object as PrimitiveType("object") and names recovered from metadata as SimpleType.
    private static bool IsObject(AstType t) => t switch
    {
        PrimitiveType { Keyword: "object" } => true,
        SimpleType { TypeArguments.Count: 0 } st => st.Identifier is "object" or "Object",
        _ => false,
    };

    /// <summary>
    /// <c>PacketBase.Import&lt;object&gt;(out Unsafe.As&lt;List&lt;A&gt;, List&lt;object&gt;&gt;(ref x), …)</c> is a shared-body
    /// artifact: the real call is <c>Import&lt;A&gt;(out x, …)</c>. The reinterpretation's first type argument still carries
    /// the concrete instantiation, so it supplies the type argument and the value can be passed directly.
    /// </summary>
    private static void RewriteSharedCallSites(SyntaxTree tree)
    {
        var calls = new List<InvocationExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is InvocationExpression inv) calls.Add(inv);
        });

        foreach (var inv in calls)
        {
            if (inv.Target is not MemberReferenceExpression mr || mr.TypeArguments.Count == 0) continue;
            if (!HasObjectArgument(mr) || inv.Parent is null) continue;

            var recovered = new List<AstType>();
            foreach (var arg in inv.Arguments)
            {
                if (FindReinterpretation(arg) is not { } site) continue;
                foreach (var t in RecoverFromReinterpretation(site, mr.TypeArguments.Count))
                    if (!recovered.Contains(t)) recovered.Add(t);
            }
            if (recovered.Count == 0) continue;

            if (inv.Annotation<InvocationResolveResult>()?.Member is IMethod method
                && DropInferableTypeArguments(inv, mr, method))
            {
                // dropped the guess; the call site's arguments now carry the instantiation
            }
            else
            {
                for (var i = 0; i < mr.TypeArguments.Count; i++)
                {
                    if (!IsObject(mr.TypeArguments.ElementAt(i))) continue;
                    mr.TypeArguments.ElementAt(i).ReplaceWith((recovered.Count == mr.TypeArguments.Count ? recovered[i] : recovered[0]).Clone());
                }
            }

            foreach (var arg in inv.Arguments)
            {
                if (arg is not DirectionExpression dir || FindReinterpretation(dir) is not { } site) continue;
                dir.Expression.ReplaceWith(site.Value.Detach());
            }
        }
    }

    private static bool HasObjectArgument(MemberReferenceExpression mr)
    {
        foreach (var t in mr.TypeArguments)
            if (IsObject(t)) return true;
        return false;
    }

    /// <summary>Matches <c>Unsafe.As&lt;Real, Shared&gt;(ref value)</c> and returns its halves.</summary>
    private static (AstType Real, AstType Shared, Expression Value)? FindReinterpretation(AstNode arg)
    {
        var invocation = arg switch
        {
            DirectionExpression dir => dir.Expression,
            _ => arg,
        };
        if (invocation is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } method, Arguments.Count: 1 } inv) return null;
        if (inv.Arguments.Single() is not DirectionExpression { Expression: var value }) return null;
        return (method.TypeArguments.ElementAt(0), method.TypeArguments.ElementAt(1), value);
    }

    /// <summary>Concrete type arguments carried by the reinterpretation's real half.</summary>
    private static List<AstType> RecoverFromReinterpretation((AstType Real, AstType Shared, Expression Value) site, int arity)
    {
        var real = site.Real;
        if (real is MemberType { TypeArguments.Count: > 0 } mt)
        {
            var args = new List<AstType>();
            foreach (var t in mt.TypeArguments)
                if (!IsObject(t)) args.Add(t);
            if (args.Count > 0) return args;
            return arity == 1 ? [mt] : [];
        }
        if (IsObject(real)) return [];
        return [real];
    }
}
