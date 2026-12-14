using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A local whose declared type is wider than the type the body uses it as. The lifter types the slot from the
/// register (or from the first store), while the source narrowed the *declaration*; the narrowing then survives only
/// as a cast at one store, so every member access on the local is CS1061 and every assignment into a narrower slot
/// (<c>Widget widget2 = widget;</c>) is CS0266.
///
/// Two independent signals prove the narrower type, and both are required:
/// <list type="bullet">
/// <item>a store that explicitly casts to it (<c>mob = (Mob)characterBase;</c>),</item>
/// <item>a slot that requires it (<c>Widget widget2 = widget;</c>) — the source could not have compiled that from the wide type.</item>
/// </list>
/// Every write is then either the declaration's initializer or a cast to that same type, so the declaration is
/// narrowed and the remaining stores take the cast the source must have had. Nothing is rewritten when a name is
/// declared more than once, is a parameter or member, or receives a cast to a different type.
/// </summary>
public static class LocalTypeNarrowing
{
    public static void Apply(SyntaxTree tree)
    {
        var enumeratorMachines = EnumeratorMachineTypes(tree);
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var memberNames = new HashSet<string>(StringComparer.Ordinal);
            foreach (var member in type.Members)
                if (member is EntityDeclaration { Name: { Length: > 0 } name })
                    memberNames.Add(name);
            if (type.TypeParameters is { Count: > 0 })
                foreach (var tp in type.TypeParameters)
                    memberNames.Add(tp.Name);

            foreach (var method in AstWalk.Collect<EntityDeclaration>(type))
                if (method is MethodDeclaration or ConstructorDeclaration or DestructorDeclaration)
                {
                    ApplyToBody(method, memberNames);
                    WidenEnumeratorLocals(method, enumeratorMachines);
                }
        }
    }

    /// <summary>
    /// Local declarations of a compiler-generated enumerator state-machine type. The source held the interface
    /// (<c>IEnumerator routine = OpenSomeMenu(…);</c>), but the lifter typed the slot from the machine it
    /// materialised, so every store of an <c>IEnumerator</c> value into it is CS0266.
    /// </summary>
    private static HashSet<string> EnumeratorMachineTypes(SyntaxTree tree)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (!td.Name.StartsWith('_') && !td.Name.StartsWith('<')) continue;
            foreach (var bt in td.BaseTypes)
                if (TypeName(bt) == "IEnumerator")
                {
                    names.Add(td.Name);
                    break;
                }
        }
        return names;
    }

    /// <summary>
    /// The compiler names every iterator/async state machine <c>_&lt;Method&gt;d__N</c> (or <c>&lt;Method&gt;d__N</c>);
    /// display classes are <c>__c…</c> and have no <c>d__</c>, so the name alone identifies a machine, including one
    /// declared in a different file than the local that uses it.
    /// </summary>
    private static bool IsStateMachineName(string name) =>
        (name.StartsWith('_') || name.StartsWith('<')) && name.Contains("d__");

    /// <summary>
    /// Widens such a local to <c>IEnumerator</c> when a store into it is a call (the caller's real shape) and it is
    /// never used as a member receiver or a cast operand — the two uses that need the machine type itself.
    /// </summary>
    private static void WidenEnumeratorLocals(EntityDeclaration method, HashSet<string> machines)
    {
        var body = (method as MethodDeclaration)?.Body
            ?? (method as ConstructorDeclaration)?.Body
            ?? (method as DestructorDeclaration)?.Body;
        if (body is null) return;

        foreach (var statement in AstWalk.Collect<VariableDeclarationStatement>(body))
        {
            var declared = TypeName(statement.Type);
            if (declared is null || !(machines.Contains(declared) || IsStateMachineName(declared))) continue;
            foreach (var variable in statement.Variables)
            {
                var name = variable.Name;
                var storesCall = false;
                foreach (var assignment in AstWalk.Collect<AssignmentExpression>(body))
                    if (assignment.Operator == AssignmentOperatorType.Assign
                        && assignment.Left is IdentifierExpression { Identifier: var left } && left == name
                        && assignment.Right is InvocationExpression)
                    {
                        storesCall = true;
                        break;
                    }
                if (!storesCall) continue;

                var needsMachine = false;
                foreach (var id in AstWalk.Collect<IdentifierExpression>(body))
                {
                    if (id.Identifier != name) continue;
                    if (id.Parent is MemberReferenceExpression member && ReferenceEquals(member.Target, id)) { needsMachine = true; break; }
                    if (id.Parent is CastExpression cast && ReferenceEquals(cast.Expression, id)) { needsMachine = true; break; }
                }
                if (needsMachine) continue;

                statement.Type = new SimpleType("IEnumerator");
                break;
            }
        }
    }

    private static void ApplyToBody(EntityDeclaration method, HashSet<string> memberNames)
    {
        var body = (method as MethodDeclaration)?.Body
            ?? (method as ConstructorDeclaration)?.Body
            ?? (method as DestructorDeclaration)?.Body;
        if (body is null) return;

        var parameterNames = new HashSet<string>(StringComparer.Ordinal);
        IEnumerable<ParameterDeclaration> parameters = method switch
        {
            MethodDeclaration md => md.Parameters,
            ConstructorDeclaration cd => cd.Parameters,
            _ => Array.Empty<ParameterDeclaration>(),
        };
        foreach (var p in parameters)
            parameterNames.Add(p.Name);

        var declarations = new Dictionary<string, List<VariableDeclarationStatement>>(StringComparer.Ordinal);
        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(body))
            foreach (var v in vds.Variables)
            {
                if (!declarations.TryGetValue(v.Name, out var list))
                    declarations[v.Name] = list = [];
                list.Add(vds);
            }

        var writes = new Dictionary<string, List<AssignmentExpression>>(StringComparer.Ordinal);
        foreach (var assignment in AstWalk.Collect<AssignmentExpression>(body))
        {
            if (assignment.Operator != AssignmentOperatorType.Assign) continue;
            if (assignment.Left is not IdentifierExpression id) continue;
            if (!writes.TryGetValue(id.Identifier, out var list))
                writes[id.Identifier] = list = [];
            list.Add(assignment);
        }

        foreach (var (name, declared) in declarations)
        {
            if (declared.Count != 1) continue;
            if (memberNames.Contains(name) || parameterNames.Contains(name)) continue;
            var statement = declared[0];
            var variable = statement.Variables.First();
            var declaredName = TypeName(statement.Type);
            if (declaredName is null || declaredName == "var") continue;

            // Signal A: a store that casts to the narrower type, and no store that casts to anything else.
            string? narrow = null;
            var ambiguous = false;
            foreach (var write in writes.GetValueOrDefault(name) ?? [])
            {
                if (write.Right is not CastExpression cast) continue;
                var castName = TypeName(cast.Type);
                if (castName is null) continue;
                if (narrow is null) narrow = castName;
                else if (narrow != castName) ambiguous = true;
            }
            if (narrow is null || ambiguous || narrow == declaredName) continue;
            if (statement.Type is PrimitiveType) continue;

            // Signal B: some slot requires the narrower type.
            if (!RequiresType(body, narrow, name)) continue;

            var narrowType = (AstType)((CastExpression)(writes[name].First(w => w.Right is CastExpression c && TypeName(c.Type) == narrow)).Right).Type.Clone();
            statement.Type = (AstType)narrowType.Clone();

            if (variable.Initializer is { } init && init is not NullReferenceExpression and not DefaultValueExpression)
            {
                var value = init.Detach();
                variable.Initializer = new CastExpression((AstType)narrowType.Clone(), value);
            }

            foreach (var write in writes[name])
            {
                if (write.Right is CastExpression c && TypeName(c.Type) == narrow) continue;
                if (write.Right is NullReferenceExpression or DefaultValueExpression) continue;
                var value = write.Right.Detach();
                write.Right = new CastExpression((AstType)narrowType.Clone(), value);
            }
        }
    }

    /// <summary>True when a declaration or assignment of the narrower type is initialized from <paramref name="name"/>.</summary>
    private static bool RequiresType(BlockStatement body, string typeName, string name)
    {
        foreach (var v in AstWalk.Collect<VariableInitializer>(body))
        {
            if (v.Parent is not VariableDeclarationStatement statement) continue;
            if (TypeName(statement.Type) != typeName) continue;
            if (v.Initializer is IdentifierExpression { Identifier: var id } && id == name) return true;
        }
        return false;
    }

    private static string? TypeName(AstType type) => type switch
    {
        SimpleType st => st.Identifier,
        MemberType mt => mt.MemberName,
        PrimitiveType pt => pt.Keyword,
        _ => null,
    };
}
