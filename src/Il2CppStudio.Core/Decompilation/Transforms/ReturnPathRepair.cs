using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A value-returning body that can still fall off its end. The lift kept every <c>return</c> it recovered but lost the
/// exit that produced the trailing value; a reconstructed coroutine's closure lost its last return the same way. C#
/// rejects both shapes (CS0161 for a method, CS1643 for a lambda), and no value can be invented for the missing exit,
/// so the tail becomes <c>throw null;</c> — the statement the decompiler emits for a path it cannot express. Only a
/// body that provably cannot complete normally is left alone, so a method that already returns on every path gains
/// nothing.
/// </summary>
public static class ReturnPathRepair
{
    public static int Apply(AstNode root)
    {
        var added = 0;
        foreach (var method in AstWalk.Collect<MethodDeclaration>(root))
        {
            if (!method.Body.IsNull && AstWalk.IsAttachedTo(method.Body, root)
                && !IsVoid(method.ReturnType) && Needs(method.Body))
            {
                method.Body.Add(ThrowNull());
                added++;
            }
        }
        // A getter is the only accessor that returns a value; a setter's `void` spelling is not worth trusting.
        foreach (var accessor in AstWalk.Collect<Accessor>(root))
        {
            if (accessor.Body.IsNull || !AstWalk.IsAttachedTo(accessor.Body, root) || !IsGetter(accessor)) continue;
            if (!IsVoid(accessor.ReturnType) && Needs(accessor.Body))
            {
                accessor.Body.Add(ThrowNull());
                added++;
            }
        }
        // A lambda's return type is the delegate's, not the syntax's: the body itself decides whether a value is
        // expected, because only a value-returning lambda can contain `return <expr>`.
        foreach (var lambda in AstWalk.Collect<LambdaExpression>(root))
        {
            if (lambda.Body is BlockStatement body && AstWalk.IsAttachedTo(body, root) && NeedsAnonymous(body))
            {
                body.Add(ThrowNull());
                added++;
            }
        }
        foreach (var anonymous in AstWalk.Collect<AnonymousMethodExpression>(root))
        {
            if (!anonymous.Body.IsNull && AstWalk.IsAttachedTo(anonymous.Body, root) && NeedsAnonymous(anonymous.Body))
            {
                anonymous.Body.Add(ThrowNull());
                added++;
            }
        }
        return added;
    }

    /// <summary>
    /// A value-returning body that can reach its closing brace. An iterator may fall off its end by design, so a body
    /// holding <c>yield</c> is never a candidate.
    /// </summary>
    private static bool Needs(BlockStatement body)
    {
        if (HasOwnYield(body)) return false;
        return !CompletesNever(body);
    }

    /// <summary>
    /// A `yield` in this method's own body makes it an iterator. One inside a nested lambda or local function does
    /// not — that closure is its own iterator, and the enclosing method still has to return its own value.
    /// </summary>
    private static bool HasOwnYield(AstNode body)
    {
        var stack = new Stack<AstNode>(32);
        stack.Push(body);
        while (stack.Count > 0)
        {
            var node = stack.Pop();
            if (node is YieldReturnStatement or YieldBreakStatement) return true;
            if (node != body && node is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement)
                continue;
            for (var child = node.FirstChild; child is not null; child = child.NextSibling) stack.Push(child);
        }
        return false;
    }

    /// <summary>
    /// The same for a delegate body, whose declared type is unknown here. An empty delegate body is legitimate for a
    /// void delegate (and is how an unrecovered wait predicate appears), so only a body that already returns a value
    /// somewhere is treated as the `Func` whose missing exit the compiler reports as CS1643.
    /// </summary>
    private static bool NeedsAnonymous(BlockStatement body) =>
        AstWalk.HasAny(body, n => n is ReturnStatement { Expression.IsNull: false }) && Needs(body);

    private static bool IsVoid(AstType? type) => type is null || type.ToString() == "void";

    private static bool IsGetter(Accessor accessor) => accessor.Parent switch
    {
        PropertyDeclaration property => property.Getter == accessor,
        IndexerDeclaration indexer => indexer.Getter == accessor,
        _ => false,
    };

    private static ThrowStatement ThrowNull() => new(new NullReferenceExpression());

    /// <summary>True when control provably cannot reach the end of <paramref name="node"/>.</summary>
    private static bool CompletesNever(AstNode? node) => node switch
    {
        null => false,
        ReturnStatement or ThrowStatement or GotoStatement or YieldBreakStatement => true,
        BlockStatement block => BlockCompletesNever(block),
        UnsafeStatement block => CompletesNever(block.Body),
        IfElseStatement branch => CompletesNever(branch.TrueStatement)
            && !branch.FalseStatement.IsNull && CompletesNever(branch.FalseStatement),
        // Every section must end in a jump and a `default` must exist, otherwise some value falls through.
        SwitchStatement selector => selector.SwitchSections.Any(s => s.CaseLabels.Any(l => l.Expression.IsNull))
            && selector.SwitchSections.All(s => s.Statements.Count > 0 && CompletesNever(s.Statements.Last())),
        WhileStatement loop => IsAlwaysTrue(loop.Condition) && !BreaksOut(loop),
        DoWhileStatement loop => IsAlwaysTrue(loop.Condition) && !BreaksOut(loop),
        ForStatement loop => loop.Condition.IsNull && !BreaksOut(loop),
        TryCatchStatement guarded => CompletesNever(guarded.TryBlock)
            && guarded.CatchClauses.All(c => CompletesNever(c.Body)),
        _ => false,
    };

    /// <summary>
    /// A block ends only where its last statement ends. A label anywhere in it is a re-entry point, so something can
    /// jump back in after the statement that looked terminal (`goto IL_x;` followed by `IL_x: cleanup;` — the shape a
    /// recovered coroutine tail has), and the block is treated as able to reach its end.
    /// </summary>
    private static bool BlockCompletesNever(BlockStatement block) =>
        block.Statements.LastOrDefault() is { } last
        && CompletesNever(last)
        && !block.Statements.OfType<LabelStatement>().Any();

    /// <summary>A `break` of this loop (not of a loop nested inside it) ends the endless loop.</summary>
    private static bool BreaksOut(AstNode loop)
    {
        foreach (var jump in AstWalk.Collect<BreakStatement>(loop))
        {
            var owner = jump.Parent;
            while (owner is not null && owner is not (WhileStatement or DoWhileStatement or ForStatement or SwitchStatement))
                owner = owner.Parent;
            if (owner == loop) return true;
        }
        return false;
    }

    private static bool IsAlwaysTrue(Expression condition) =>
        condition is PrimitiveExpression { Value: true } || condition.ToString() == "true";
}
