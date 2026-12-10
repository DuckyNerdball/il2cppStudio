using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Reconstructs <c>foreach</c> loops from <c>IEnumerator e = coll.GetEnumerator(); while (e.MoveNext()) { T x = (T)e.Current; … }</c>.
/// </summary>
public static class ForeachRestorer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        var whiles = AstWalk.Collect<WhileStatement>(tree);
        if (whiles.Count == 0) return;

        if (flags.HasGetEnumerator)
        {
            foreach (var ws in whiles)
            {
                if (ws.Parent is not BlockStatement parent) continue;
                if (ws.PrevSibling is not VariableDeclarationStatement { Variables.Count: 1 } enumDecl) continue;
                var enumVar = enumDecl.Variables.Single();
                if (enumVar.Initializer is not InvocationExpression { Arguments.Count: 0, Target: MemberReferenceExpression { MemberName: "GetEnumerator" } getEnum })
                    continue;
                if (ws.Condition is not InvocationExpression { Arguments.Count: 0, Target: MemberReferenceExpression { MemberName: "MoveNext", Target: IdentifierExpression moveId } }
                    || moveId.Identifier != enumVar.Name) continue;
                if (ws.EmbeddedStatement is not BlockStatement loopBody
                    || loopBody.Statements.FirstOrDefault() is not VariableDeclarationStatement { Variables.Count: 1 } itemDecl)
                    continue;
                var itemVar = itemDecl.Variables.Single();
                Expression curExpr = itemVar.Initializer;
                if (curExpr is CastExpression cast) curExpr = cast.Expression;
                if (curExpr is not MemberReferenceExpression { MemberName: "Current", Target: IdentifierExpression curId }
                    || curId.Identifier != enumVar.Name) continue;

                var allUses = 0;
                AstWalk.Visit<IdentifierExpression>(parent, i => { if (i.Identifier == enumVar.Name) allUses++; });
                if (allUses != 2) continue;

                itemDecl.Remove();
                var fe = new ForeachStatement
                {
                    VariableType = itemDecl.Type.Clone(),
                    VariableDesignation = new SingleVariableDesignation { Identifier = itemVar.Name },
                    InExpression = getEnum.Target.Detach(),
                    EmbeddedStatement = loopBody.Detach(),
                };
                ws.ReplaceWith(fe);
                enumDecl.Remove();
            }
        }
        RestoreForLoops(whiles);
    }

    private static void RestoreForLoops(List<WhileStatement> whiles)
    {
        foreach (var ws in whiles)
        {
            if (ws.Parent is not BlockStatement) continue;
            if (ws.PrevSibling is not VariableDeclarationStatement { Variables.Count: 1 } initDecl) continue;
            var loopVar = initDecl.Variables.Single();
            if (loopVar.Initializer.IsNull) continue;
            if (!AstWalk.HasAny(ws.Condition, n => n is IdentifierExpression i && i.Identifier == loopVar.Name)
                && ws.Condition is not IdentifierExpression ci || (ws.Condition is IdentifierExpression ci2 && ci2.Identifier != loopVar.Name))
            {
                if (!HasIdentifier(ws.Condition, loopVar.Name)) continue;
            }
            if (ws.EmbeddedStatement is not BlockStatement body || body.Statements.Count < 2) continue;
            if (AstWalk.HasAny<ContinueStatement>(body)) continue;
            if (body.Statements.LastOrDefault() is not ExpressionStatement stepStmt) continue;
            if (!IsLoopStep(stepStmt.Expression, loopVar.Name)) continue;
            if (UsedAfter(ws, loopVar.Name)) continue;
            FoldStepTemps(body, stepStmt);
            // A step that still reads a local declared inside the body cannot move into the for-iterator: the
            // declaration would stay behind and the iterator would name a variable that is out of scope (CS0103),
            // besides dropping the increment the loop needs to terminate.
            if (StepReadsBodyLocal(body, stepStmt)) continue;
            NormalizeIncrement(stepStmt);

            stepStmt.Remove();
            var forStmt = new ForStatement
            {
                Condition = ws.Condition.Detach(),
                EmbeddedStatement = body.Detach(),
            };
            forStmt.Initializers.Add(initDecl.Detach());
            forStmt.Iterators.Add(stepStmt);
            ws.ReplaceWith(forStmt);
        }
    }

    /// <summary>
    /// The compiler snapshot shape of an increment — <c>int t = i + 1; …; i = t;</c> — becomes <c>i = i + 1</c> so the step
    /// carries its own value. Only when the temp is written once, read only by the step, and nothing in between can change
    /// the value it was computed from.
    /// </summary>
    private static void FoldStepTemps(BlockStatement body, ExpressionStatement stepStmt)
    {
        if (stepStmt.Expression is not (AssignmentExpression or UnaryOperatorExpression)) return;
        var stmts = body.Statements.ToList();
        var stepIndex = stmts.IndexOf(stepStmt);
        if (stepIndex <= 0) return;

        foreach (var temp in stmts.Take(stepIndex).OfType<VariableDeclarationStatement>().SelectMany(d => d.Variables))
        {
            if (temp.Initializer.IsNull || !HasIdentifier(stepStmt.Expression, temp.Name)) continue;
            // Moving the value into the iterator also moves when it is evaluated, which is only safe for a pure one.
            if (AstWalk.HasAny(temp.Initializer, static n => n is InvocationExpression or ObjectCreateExpression or AssignmentExpression)) continue;
            var decl = temp.Parent as VariableDeclarationStatement;
            if (decl is null || decl.Variables.Count != 1) continue;
            var uses = 0;
            AstWalk.Visit<IdentifierExpression>(body, id =>
            {
                if (id.Identifier == temp.Name) uses++;
            });
            if (uses != 1) continue;   // the step is the only reader

            // Folding moves the value's evaluation from the declaration to the step, so nothing in between may
            // change an input of the initializer.
            var inputs = new HashSet<string>(StringComparer.Ordinal);
            AstWalk.Visit<IdentifierExpression>(temp.Initializer, id => inputs.Add(id.Identifier));
            var declIndex = stmts.IndexOf(decl);
            var blocked = false;
            for (var i = declIndex + 1; i < stepIndex && !blocked; i++)
                blocked = WritesAny(stmts[i], inputs);
            if (blocked) continue;

            var init = temp.Initializer.Detach();
            foreach (var id in AstWalk.Collect<IdentifierExpression>(stepStmt.Expression, id => id.Identifier == temp.Name))
                id.ReplaceWith(init.Clone());
            decl.Remove();
            return;
        }
    }

    /// <summary><c>i = i + 1</c> / <c>i = i - 1</c> in a loop head is a post-increment.</summary>
    private static void NormalizeIncrement(ExpressionStatement stepStmt)
    {
        if (stepStmt.Expression is not AssignmentExpression
            {
                Operator: AssignmentOperatorType.Assign,
                Left: IdentifierExpression left,
                Right: BinaryOperatorExpression { Left: IdentifierExpression stepId, Right: PrimitiveExpression { Value: 1 } } bin,
            }) return;
        if (stepId.Identifier != left.Identifier) return;
        if (bin.Operator is not (BinaryOperatorType.Add or BinaryOperatorType.Subtract)) return;
        stepStmt.Expression = new UnaryOperatorExpression(
            bin.Operator == BinaryOperatorType.Add ? UnaryOperatorType.PostIncrement : UnaryOperatorType.PostDecrement,
            new IdentifierExpression(left.Identifier));
    }

    private static bool WritesAny(Statement stmt, HashSet<string> names) => AstWalk.HasAny(stmt, n => n switch
    {
        AssignmentExpression { Left: IdentifierExpression l } => names.Contains(l.Identifier),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement, Expression: IdentifierExpression u }
            => names.Contains(u.Identifier),
        _ => false,
    });

    private static bool StepReadsBodyLocal(BlockStatement body, ExpressionStatement stepStmt)
    {
        var locals = new HashSet<string>(StringComparer.Ordinal);
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(body))
            foreach (var v in decl.Variables) locals.Add(v.Name);
        return locals.Count > 0
            && AstWalk.HasAny(stepStmt.Expression, n => n is IdentifierExpression id && locals.Contains(id.Identifier));
    }

    private static bool HasIdentifier(AstNode root, string name) =>
        (root is IdentifierExpression id && id.Identifier == name)
        || AstWalk.HasAny(root, n => n is IdentifierExpression i && i.Identifier == name);

    private static bool IsLoopStep(Expression expr, string name) => expr switch
    {
        AssignmentExpression { Left: IdentifierExpression l } when l.Identifier == name => true,
        UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement, Expression: IdentifierExpression u } when u.Identifier == name => true,
        _ => false,
    };

    private static bool UsedAfter(Statement stmt, string name)
    {
        for (var next = stmt.NextSibling; next is not null; next = next.NextSibling)
            if (HasIdentifier(next, name))
                return true;
        return false;
    }
}
