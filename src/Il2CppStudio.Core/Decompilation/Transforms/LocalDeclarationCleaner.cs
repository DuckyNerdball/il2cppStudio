using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Eliminates completely unused local variable declarations (including dead <c>= default(T)</c> locals) and
/// sinks hoisted <c>T v = default(T);</c> declarations down to their first dominating assignment
/// (<c>T v = expr;</c> or inline <c>out T v</c>) when safe with respect to labels and definite assignment.
/// </summary>
public static class LocalDeclarationCleaner
{
    public static void Apply(SyntaxTree tree)
    {
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = entity switch
            {
                MethodDeclaration m => m.Body,
                ConstructorDeclaration c => c.Body,
                Accessor a => a.Body,
                OperatorDeclaration o => o.Body,
                DestructorDeclaration d => d.Body,
                _ => BlockStatement.Null,
            };
            if (body.IsNull) continue;

            var changed = true;
            while (changed)
            {
                changed = false;
                var blocks = new List<BlockStatement> { body };
                AstWalk.CollectInto(body, blocks);
                foreach (var block in blocks)
                {
                    if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;
                    if (CleanBlock(block))
                        changed = true;
                }
            }
        }
    }

    private static bool CleanBlock(BlockStatement block)
    {
        var any = false;
        var progress = true;
        while (progress)
        {
            progress = false;
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                if (decl.Modifiers.HasFlag(Modifiers.Const) || decl.Type is ComposedType { HasRefSpecifier: true })
                    continue;

                var v = decl.Variables.Single();
                var name = v.Name;

                // 1. Dead unused local declaration with pure initializer (e.g., `int num = default(int);`)
                var hasAnyRef = false;
                for (var j = 0; j < stmts.Count; j++)
                {
                    if (j == i) continue;
                    if (ContainsIdentifier(stmts[j], name))
                    {
                        hasAnyRef = true;
                        break;
                    }
                }
                if (!hasAnyRef && IsSafeDeadInitializer(v.Initializer))
                {
                    decl.Remove();
                    progress = true;
                    any = true;
                    break;
                }

                // 2. Sink hoisted `T v = default(T);` to its first dominating assignment or `out T v`
                if (v.Initializer is not DefaultValueExpression || decl.Type is SimpleType { Identifier: "var" })
                    continue;

                if (TrySinkDeclaration(block, stmts, i, decl, name))
                {
                    progress = true;
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    private static bool TrySinkDeclaration(
        BlockStatement block,
        List<Statement> stmts,
        int declIdx,
        VariableDeclarationStatement decl,
        string name)
    {
        // Rule: must not be referenced before declIdx (already impossible for its own decl unless shadowed)
        // and find first/last statement after declIdx that references `name`.
        var firstIdx = -1;
        var lastIdx = -1;
        for (var j = declIdx + 1; j < stmts.Count; j++)
        {
            if (ContainsIdentifier(stmts[j], name))
            {
                if (firstIdx < 0) firstIdx = j;
                lastIdx = j;
            }
        }
        if (firstIdx < 0) return false;

        var firstStmt = stmts[firstIdx];
        if (firstStmt is LabelStatement) return false;

        // Dominance & jump safety: no GotoStatement can precede `firstIdx`,
        // because a goto jumping into `stmts[firstIdx + 1 ..]` would bypass `firstIdx` before reading `name`.
        for (var j = 0; j < firstIdx; j++)
        {
            if (stmts[j] is GotoStatement || AstWalk.HasAny<GotoStatement>(stmts[j]))
                return false;
        }

        // Case A: Direct unconditional assignment `name = rhs;` at firstIdx, where rhs does not read `name`.
        if (firstStmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lhs,
                    Right: var rhs
                }
            }
            && lhs.Identifier == name
            && !ContainsIdentifier(rhs, name))
        {
            var newDecl = new VariableDeclarationStatement(decl.Type.Clone(), name, rhs.Detach());
            firstStmt.ReplaceWith(newDecl);
            decl.Remove();
            return true;
        }

        // Case B: First reference is an unconditional `out name` argument in an ExpressionStatement or IfElseStatement condition.
        if (TryFindUnconditionalOutUse(firstStmt, name, out var dirExpr))
        {
            if (firstStmt is IfElseStatement ifs
                && (!ifs.FalseStatement.IsNull && ContainsIdentifier(ifs.FalseStatement, name)))
                return false;

            var outVar = new OutVarDeclarationExpression(decl.Type.Clone(), name);
            dirExpr.ReplaceWith(outVar);
            decl.Remove();
            return true;
        }

        return false;
    }

    private static bool TryFindUnconditionalOutUse(Statement stmt, string name, out DirectionExpression outDir)
    {
        outDir = null!;
        AstNode? root = stmt switch
        {
            ExpressionStatement es => es.Expression,
            VariableDeclarationStatement { Variables.Count: 1 } vds => vds.Variables.Single().Initializer,
            IfElseStatement ifs => ifs.Condition,
            _ => null,
        };
        if (root is null || root.IsNull) return false;

        var allRefs = AstWalk.Collect<IdentifierExpression>(stmt, id => id.Identifier == name);
        var inRootRefs = AstWalk.Collect<IdentifierExpression>(root, id => id.Identifier == name);
        if (inRootRefs.Count != 1) return false;
        var soleRef = inRootRefs[0];
        if (soleRef.Parent is not DirectionExpression { FieldDirection: FieldDirection.Out } dir)
            return false;

        // Ensure `dir` is unconditionally evaluated (not nested inside &&, ||, ??, or ?: relative to `root`).
        for (AstNode? cur = dir.Parent; cur is not null && cur != root.Parent; cur = cur.Parent)
        {
            if (cur is ConditionalExpression) return false;
            if (cur is BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr or BinaryOperatorType.NullCoalescing })
                return false;
            if (cur == root) break;
        }

        // If `stmt` is ExpressionStatement or VariableDeclarationStatement, ensure `name` wasn't also referenced outside `dir` (allRefs.Count == 1).
        if (stmt is ExpressionStatement or VariableDeclarationStatement && allRefs.Count != 1)
            return false;

        outDir = dir;
        return true;
    }

    private static bool IsSafeDeadInitializer(Expression init)
    {
        if (init.IsNull) return true;
        if (init is DefaultValueExpression or NullReferenceExpression or PrimitiveExpression or ThisReferenceExpression or IdentifierExpression)
            return true;
        if (init is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus, Expression: PrimitiveExpression })
            return true;
        return EmptyIfRemover.IsPure(init);
    }

    private static bool ContainsIdentifier(AstNode root, string name) =>
        AstWalk.HasAny(root, n => n is IdentifierExpression id && id.Identifier == name);
}
