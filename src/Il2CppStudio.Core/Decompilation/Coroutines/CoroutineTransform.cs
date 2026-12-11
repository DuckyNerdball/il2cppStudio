using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Reconstructs C# iterator methods (Unity coroutines) from their compiler-generated state machines: the factory
/// (<c>return new &lt;BootTimer&gt;d__14(0) { &lt;&gt;4__this = this };</c>) gets a <c>yield</c>-based body rebuilt from
/// <c>MoveNext</c>, and the state machine class — with its <c>&lt;&gt;1__state</c>, <c>&lt;&gt;2__current</c>,
/// explicit <c>IEnumerator.Current</c>/<c>Reset</c>/<c>Dispose</c> — is hidden. User locals keep their names.
/// Any shape that is not understood is left exactly as decompiled, and the reason is reported.
/// </summary>
public static class CoroutineTransform
{
    public static int Apply(SyntaxTree tree, Action<string, string>? report = null) =>
        Apply(tree, AstWalk.ScanFlags(tree), report);

    internal static int Apply(SyntaxTree tree, in TreeFlags flags, Action<string, string>? report = null,
        IReadOnlySet<string>? referencedElsewhere = null)
    {
        if (!flags.HasCompilerGeneratedTypes) return 0;
        var rebuilt = 0;
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (StateMachineInfo.TryCreate(type) is not { } info || type.Parent is not TypeDeclaration outer) continue;
            var factory = SelectFactory(outer, info, type);
            if (factory is null) { report?.Invoke(type.Name, "factory method not found"); continue; }

            var body = (BlockStatement)info.MoveNext.Body.Clone();
            YieldRewriter.NormalizeBoolResultReturn(body);
            YieldRewriter.InlineSharedStateReturns(body);
            var labels = new Dictionary<long, string>();
            var layout = DispatchLayout.Build(body, YieldRewriter.ResumeStates(body), labels);
            if (layout is null) { report?.Invoke(type.Name, "state dispatch at the top of MoveNext not recognized"); continue; }
            var newBody = new BlockStatement();
            foreach (var s in layout) newBody.Statements.Add(s);

            var parameters = factory.Parameters.Select(p => p.Name).ToHashSet();
            AvoidHoistedLocalCollisions(newBody, info, parameters);
            LocalCleanup.Run(newBody);
            if (!YieldRewriter.Rewrite(newBody, info, labels, parameters, out var failure))
            {
                report?.Invoke(type.Name, failure!);
                continue;
            }
            if (type.GetSymbol() is { } machineType && newBody.Descendants.OfType<ThisReferenceExpression>()
                .Any(self => Equals(self.Annotation<ResolveResult>()?.Type.GetDefinition(), machineType)))
            {
                report?.Invoke(type.Name, "iterator body still uses the state machine instance");
                continue;
            }
            LocalCleanup.Run(newBody);
            GotoSimplifier.Simplify(newBody);
            LocalCleanup.Run(newBody);
            LocalCleanup.MergeDeclarations(newBody, info.HoistedLocals.Values);
            RemovePureDiscards(newBody);
            TempInliner.Run(newBody);
            var known = ScopeRepair.KnownLocals(info.MoveNext.Body, info.HoistedLocals.Values);
            foreach (var (n, t) in info.ClosureLocals) known.TryAdd(n, t);
            // A state-machine copy of a parameter is that parameter: declaring it again would shadow the argument the
            // reconstructed method already takes (CS0136).
            foreach (var p in factory.Parameters) known.Remove(p.Name);
            ScopeRepair.Run(newBody, known);
            if (!newBody.Descendants.OfType<YieldReturnStatement>().Any())
            {
                report?.Invoke(type.Name, "no 'yield return' recovered - the lifted MoveNext body is incomplete");
                continue;
            }

            factory.Body = newBody;
            ThisQualifier.Simplify(factory);
            foreach (var m in outer.Members.OfType<MethodDeclaration>().Where(m => m != factory && !m.Body.IsNull))
                TempInliner.Run(m.Body);
            FactoryCallSites.Collapse(outer, type.Name, factory);
            var keepMachine = StillReferenced(tree, type)
                || (referencedElsewhere is not null && referencedElsewhere.Contains($"{outer.Name}/{type.Name}"));
            if (keepMachine)
                report?.Invoke(type.Name, "body reconstructed, but a call site still constructs the state machine directly - class kept so the code compiles");
            else RemoveWithComments(type);
            var disposition = keepMachine ? "retained" : "hidden";
            var comment = new Comment($" Il2CppStudio: coroutine reconstructed from {type.Name}.MoveNext (state machine class {disposition}).");
            if (newBody.Statements.FirstOrDefault() is { } first) newBody.InsertChildBefore(first, comment, Roles.Comment);
            else newBody.AddChild(comment, Roles.Comment);
            rebuilt++;
        }
        return rebuilt;
    }

    private static void AvoidHoistedLocalCollisions(BlockStatement body, StateMachineInfo info, HashSet<string> parameters)
    {
        var bound = body.Descendants.OfType<VariableInitializer>().Select(v => v.Name)
            .Concat(parameters).ToHashSet(StringComparer.Ordinal);
        var taken = body.Descendants.OfType<IdentifierExpression>().Select(i => i.Identifier)
            .Concat(bound).Concat(info.HoistedLocals.Values.Select(local => local.Name))
            .ToHashSet(StringComparer.Ordinal);
        foreach (var (field, local) in info.HoistedLocals.ToArray())
        {
            if (bound.Add(local.Name)) continue;
            var suffix = 2;
            string name;
            do { name = local.Name + suffix++; } while (!taken.Add(name));
            info.HoistedLocals[field] = (name, local.Type);
            if (info.ClosureLocals.Remove(local.Name))
                info.ClosureLocals[name] = local.Type;
        }
    }

    /// <summary>
    /// Picks the factory method that constructs this machine. A method name can be overloaded, and only one overload
    /// copies this machine's parameters, so a plain first-match attaches the body to a signature that does not own its
    /// fields (every parameter the machine stored then reads as an undefined name). Candidates are scored by how many
    /// of the machine's parameter copies the candidate actually receives; ties keep the earlier candidate.
    /// </summary>
    private static MethodDeclaration? SelectFactory(TypeDeclaration outer, StateMachineInfo info, TypeDeclaration machine)
    {
        // Explicit interface implementations name the machine after the full interface method
        // (dashes) while the factory's name is the dotted short form: compare trailing
        // segments, scoring disambiguates overloads.
        static string LastSegment(string s) => s.Split('.', ':', '-').LastOrDefault(x => x.Length > 0) ?? s;
        var shortName = LastSegment(info.MethodName);
        var candidates = outer.Members.OfType<MethodDeclaration>()
            .Where(m => (m.Name == info.MethodName || LastSegment(m.Name) == shortName) && !m.Body.IsNull
                        && m.Body.Descendants.OfType<ObjectCreateExpression>().Any(o => o.Type.ToString().Contains(machine.Name)))
            .ToList();
        if (candidates.Count <= 1) return candidates.FirstOrDefault();

        var copies = ParameterCopyFields(machine);
        var best = candidates[0];
        var bestScore = int.MinValue;
        foreach (var candidate in candidates)
        {
            var parameters = candidate.Parameters.Select(p => p.Name).ToHashSet(StringComparer.Ordinal);
            var matched = copies.Count(c => parameters.Contains(c));
            var score = 3 * matched - 10 * (copies.Count - matched);
            if (score > bestScore) { bestScore = score; best = candidate; }
        }
        return best;
    }

    /// <summary>
    /// The machine fields that are copies of the factory's parameters: plain-named fields, and the
    /// <c>&lt;&gt;3__x</c> / <c>__3__x</c> form. Hoisted user locals (<c>&lt;x&gt;5__N</c>), display classes
    /// (<c>&lt;&gt;8__N</c>, <c>&lt;&gt;7__wrapN</c>) and the plumbing fields are not parameter copies.
    /// </summary>
    private static List<string> ParameterCopyFields(TypeDeclaration machine)
    {
        var names = new List<string>();
        foreach (var name in machine.Members.OfType<FieldDeclaration>().SelectMany(f => f.Variables.Select(v => v.Name)))
        {
            if (StateMachineInfo.IsPlumbing(name) || name.StartsWith("<>", StringComparison.Ordinal) && !IsParameterCopyPrefix(name))
                continue;
            if (name.StartsWith("__", StringComparison.Ordinal) && !IsParameterCopyPrefix(name)) continue;
            names.Add(IsParameterCopyPrefix(name) ? name[(name.IndexOf("3__", StringComparison.Ordinal) + 3)..] : name);
        }
        return names;
    }

    private static bool IsParameterCopyPrefix(string name) =>
        name.StartsWith("<>3__", StringComparison.Ordinal) || name.StartsWith("__3__", StringComparison.Ordinal);

    /// <summary><c>_ = this;</c> / <c>_ = local;</c> have no effect (leftover register reads of the outer instance).</summary>
    private static void RemovePureDiscards(BlockStatement body)
    {
        foreach (var s in body.Descendants.OfType<ExpressionStatement>().ToList())
            if (s.Expression is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" }, Right: ThisReferenceExpression or IdentifierExpression })
                s.Remove();
    }

    /// <summary>True when any type in the tree still names this machine (qualified references are MemberTypes).</summary>
    private static bool StillReferenced(AstNode root, TypeDeclaration machine) =>
        root.Descendants.Any(n => !n.Ancestors.Contains(machine) && n != machine
            && (n is SimpleType { Identifier: var id } && id == machine.Name
                || n is MemberType { MemberName: var memberName } && memberName == machine.Name));

    private static void RemoveWithComments(AstNode node)
    {
        while (node.PrevSibling is Comment c) c.Remove();
        node.Remove();
    }
}
