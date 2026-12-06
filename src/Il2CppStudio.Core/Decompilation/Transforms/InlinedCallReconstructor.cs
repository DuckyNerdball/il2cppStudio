using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Lazily provides extracted normalized AST templates for referenced same-assembly types.</summary>
public interface IInlinedCallTemplateProvider
{
    IReadOnlyList<CalleeTemplate> GetTemplatesForType(string typeFullName);
}

/// <summary>
/// Clean-room, conservative AST de-inlining pass that matches MSVC/IL2CPP-inlined managed method
/// and property getter bodies back into direct method/property calls without creating cycles,
/// invalid visibility accesses, or side-effect reordering hazards.
/// </summary>
public static class InlinedCallReconstructor
{
    private const int MaxOutliningPasses = 3;

    public static bool Apply(
        SyntaxTree tree,
        IInlinedCallTemplateProvider? provider = null,
        string? declaringTypeFullName = null)
    {
        var callerTypes = AstWalk.Collect<TypeDeclaration>(tree);
        if (callerTypes.Count == 0 && declaringTypeFullName is null)
            return false;

        var localTemplatesByType = new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal);
        var referencedTypes = new HashSet<string>(StringComparer.Ordinal);
        foreach (var td in callerTypes)
        {
            if (td.Name.Contains('<') || td.Name.Contains('>')) continue;
            var fullName = (td.GetSymbol() as ITypeDefinition)?.FullName ?? GetTypeFullName(td);
            referencedTypes.Add(fullName);
            var list = TemplateExtractor.ExtractFromType(tree, fullName);
            if (list.Count > 0)
                localTemplatesByType[fullName] = list;
        }

        // Collect all referenced same-assembly type names from member accesses inside bodies.
        IModule? curModule = null;
        foreach (var td in callerTypes)
        {
            if (td.GetSymbol() is ITypeDefinition tdef)
            {
                curModule ??= tdef.ParentModule;
                referencedTypes.Add(tdef.FullName);
            }
        }
        if (curModule is null)
            curModule = (AstWalk.Collect<EntityDeclaration>(tree).FirstOrDefault()?.GetSymbol() as IMember)?.ParentModule;
        if (declaringTypeFullName is not null)
            referencedTypes.Add(declaringTypeFullName);

        AstWalk.Visit<MemberReferenceExpression>(tree, mr =>
        {
            if (mr.Annotation<ResolveResult>()?.Type is { } resolvedType)
                AddSameAssemblyType(resolvedType, curModule, referencedTypes);
            var targetType = mr.Target.Annotation<ResolveResult>()?.Type
                ?? (mr.Target is ParenthesizedExpression p ? p.Expression.Annotation<ResolveResult>()?.Type : null);
            if (targetType is not null)
                AddSameAssemblyType(targetType, curModule, referencedTypes);
        });
        AstWalk.Visit<VariableDeclarationStatement>(tree, vd =>
        {
            var t = vd.Type.Annotation<TypeResolveResult>()?.Type ?? vd.Variables.FirstOrDefault()?.Initializer.Annotation<ResolveResult>()?.Type;
            if (t is not null)
                AddSameAssemblyType(t, curModule, referencedTypes);
        });

        var allTemplates = new List<CalleeTemplate>();
        foreach (var typeName in referencedTypes)
        {
            if (localTemplatesByType.TryGetValue(typeName, out var localList) && localList.Count > 0)
            {
                // If single-method partial type was passed (declaringTypeFullName has provider templates), prefer fuller set if available.
                if (provider is not null && declaringTypeFullName == typeName && callerTypes.Sum(static t => t.Members.Count) <= 1)
                    allTemplates.AddRange(provider.GetTemplatesForType(typeName));
                else
                    allTemplates.AddRange(localList);
            }
            else if (provider is not null)
            {
                allTemplates.AddRange(provider.GetTemplatesForType(typeName));
            }
        }

        if (allTemplates.Count == 0)
            return false;

        // Sort longest / most specific templates first; cross-class private-access templates break ties up.
        allTemplates.Sort(static (a, b) =>
        {
            var cmp = b.Weight.CompareTo(a.Weight);
            if (cmp != 0) return cmp;
            return b.AccessesPrivateMembers.CompareTo(a.AccessesPrivateMembers);
        });

        var stmtTemplates = allTemplates.Where(static t => t.Statements.Count > 0).ToList();
        var exprTemplates = allTemplates.Where(static t => t.PureReturnExpression is not null).ToList();
        if (stmtTemplates.Count == 0 && exprTemplates.Count == 0)
            return false;

        var anyChanged = false;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            if (entity is ConstructorDeclaration) continue;
            BlockStatement body;
            string callerMethodName;
            string callerSigKey;
            bool isPropertyGetter;
            IReadOnlyList<string> callerParamNames;
            IReadOnlyList<string> callerParamShortTypes;
            if (entity is MethodDeclaration md && !md.Body.IsNull)
            {
                if (md.Name.Contains('<') || md.Name.Contains('>')) continue;
                body = md.Body;
                callerMethodName = md.Name;
                isPropertyGetter = false;
                var mdSym = md.GetSymbol() as IMethod;
                var paramList = md.Parameters.ToList();
                callerParamNames = paramList.Select(p => p.Name).ToList();
                var pTypes = new List<string>(paramList.Count);
                var pShort = new List<string>(paramList.Count);
                for (var pi = 0; pi < paramList.Count; pi++)
                {
                    var p = paramList[pi];
                    var iParam = mdSym is not null && pi < mdSym.Parameters.Count ? mdSym.Parameters[pi] : null;
                    pTypes.Add(iParam?.Type.FullName ?? p.Type.ToString());
                    pShort.Add(iParam?.Type.Name ?? ExtractShortName(p.Type));
                }
                callerParamShortTypes = pShort;
                callerSigKey = paramList.Count == 0 ? md.Name : $"{md.Name}({string.Join(',', pTypes)})";
            }
            else if (entity is Accessor acc && !acc.Body.IsNull && acc.Parent is PropertyDeclaration prop)
            {
                if (prop.Name.Contains('<') || prop.Setter == acc) continue;
                body = acc.Body;
                callerMethodName = prop.Name;
                callerSigKey = $"{prop.Name}#get";
                isPropertyGetter = true;
                callerParamNames = [];
                callerParamShortTypes = [];
            }
            else
            {
                continue;
            }

            var ownerTd = entity.Ancestors.OfType<TypeDeclaration>().FirstOrDefault();
            var ownerDef = ownerTd?.GetSymbol() as ITypeDefinition
                ?? (entity.GetSymbol() as IMember)?.DeclaringTypeDefinition
                ?? ((entity.Parent as PropertyDeclaration)?.GetSymbol() as IMember)?.DeclaringTypeDefinition;
            var ownerFullName = declaringTypeFullName ?? ownerDef?.FullName ?? (ownerTd is not null ? GetTypeFullName(ownerTd) : "");
            var ownerShortName = ownerDef?.Name ?? ownerTd?.Name ?? ownerFullName.Split('.').Last();
            var callerInfo = new CallerContext(
                ownerFullName,
                ownerShortName,
                ownerTd,
                ownerDef,
                callerMethodName,
                callerSigKey,
                isPropertyGetter,
                callerParamShortTypes,
                body.Statements.Count,
                TemplateExtractor.CountAllStatements(body.Statements),
                body.Statements.Count * 20 + CountBodyNodes(body),
                CollectDeclaredMemberNames(ownerTd, ownerDef),
                CollectLocalNames(body, callerParamNames));

            for (var pass = 0; pass < MaxOutliningPasses; pass++)
            {
                var passChanged = false;
                if (exprTemplates.Count > 0)
                    passChanged |= OutlineExpressions(body, exprTemplates, callerInfo);
                if (stmtTemplates.Count > 0)
                    passChanged |= OutlineStatements(body, stmtTemplates, callerInfo);

                if (!passChanged) break;
                anyChanged = true;

                // Refresh caller counts if the caller itself shrank after outlining.
                callerInfo.CallerStmtCount = body.Statements.Count;
                callerInfo.CallerTotalStmtCount = TemplateExtractor.CountAllStatements(body.Statements);
                callerInfo.CallerWeight = body.Statements.Count * 20 + CountBodyNodes(body);
            }
        }

        return anyChanged;
    }

    private sealed class CallerContext(
        string typeFullName,
        string typeShortName,
        TypeDeclaration? ownerTypeDecl,
        ITypeDefinition? ownerTypeDef,
        string methodName,
        string signatureKey,
        bool isPropertyGetter,
        IReadOnlyList<string> paramShortTypes,
        int callerStmtCount,
        int callerTotalStmtCount,
        int callerWeight,
        HashSet<string> ownerMemberNames,
        HashSet<string> callerLocalAndParamNames)
    {
        public string TypeFullName { get; } = typeFullName;
        public string TypeShortName { get; } = typeShortName;
        public TypeDeclaration? OwnerTypeDecl { get; } = ownerTypeDecl;
        public ITypeDefinition? OwnerTypeDef { get; } = ownerTypeDef;
        public string MethodName { get; } = methodName;
        public string SignatureKey { get; } = signatureKey;
        public bool IsPropertyGetter { get; } = isPropertyGetter;
        public IReadOnlyList<string> ParamShortTypes { get; } = paramShortTypes;
        public int CallerStmtCount { get; set; } = callerStmtCount;
        public int CallerTotalStmtCount { get; set; } = callerTotalStmtCount;
        public int CallerWeight { get; set; } = callerWeight;
        public HashSet<string> OwnerMemberNames { get; } = ownerMemberNames;
        public HashSet<string> CallerLocalAndParamNames { get; } = callerLocalAndParamNames;
    }

    // ------------------------------------------------------------------ expression outlining

    private static bool OutlineExpressions(BlockStatement body, List<CalleeTemplate> templates, CallerContext caller)
    {
        var changed = false;
        var aliases = BuildBlockAliasMap(body, caller);

        // 1. Direct expression replacement (bottom-up).
        foreach (var node in AstWalk.Collect<Expression>(body).AsEnumerable().Reverse())
        {
            if (node.Parent is null || !AstWalk.IsAttachedTo(node, body)) continue;
            if (node is PrimitiveExpression or IdentifierExpression or ThisReferenceExpression or NullReferenceExpression)
                continue;
            if (node.Parent is AssignmentExpression a && a.Left == node) continue;
            if (node.Parent is DirectionExpression) continue;

            foreach (var tmpl in templates)
            {
                if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is null) continue;
                var bindings = new MatchBindings();
                Expression? receiver = null;
                bool receiverIsExplicitThis = false;
                if (!MatchExpr(tmpl.PureReturnExpression, node, tmpl, caller, aliases, bindings, ref receiver, ref receiverIsExplicitThis))
                    continue;
                if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, receiverIsExplicitThis, isExpr: true))
                    continue;
                if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression, bindings))
                    continue;

                var rep = BuildCallOrPropertyExpr(tmpl, caller, receiver, receiverIsExplicitThis, bindings);
                if (rep is null) continue;
                node.ReplaceWith(rep);
                changed = true;
                break;
            }
        }

        // 2. Boolean conjunction/De Morgan outlining inside `&&` and `||` chains (`!a || !b` -> `!GetActionKeyDown(...)`).
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(body, static b =>
            b.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr).AsEnumerable().Reverse())
        {
            if (bin.Parent is null || !AstWalk.IsAttachedTo(bin, body)) continue;
            if (bin.Parent is BinaryOperatorExpression parentBin && parentBin.Operator == bin.Operator)
                continue; // process maximal chain root

            var op = bin.Operator;
            var chain = new List<Expression>();
            FlattenLogicChain(bin, op, chain);
            if (chain.Count < 2) continue;

            var chainChanged = false;
            for (var idx = 0; idx + 1 < chain.Count; idx++)
            {
                foreach (var tmpl in templates)
                {
                    if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is not BinaryOperatorExpression tBin)
                        continue;

                    if (op == BinaryOperatorType.ConditionalAnd && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                    {
                        if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: false, tmpl, caller, aliases, out var rep))
                        {
                            ReplaceChainPair(bin, ref chain, idx, rep);
                            chainChanged = true;
                            changed = true;
                            break;
                        }
                    }
                    else if (op == BinaryOperatorType.ConditionalOr && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                    {
                        // De Morgan: `!(A && B)` == `!A || !B`
                        if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: true, tmpl, caller, aliases, out var innerCall))
                        {
                            var negRep = new UnaryOperatorExpression(UnaryOperatorType.Not, innerCall);
                            ReplaceChainPair(bin, ref chain, idx, negRep);
                            chainChanged = true;
                            changed = true;
                            break;
                        }
                    }
                }
                if (chainChanged) break;
            }
        }

        return changed;
    }

    private static bool TryMatchAdjacentPair(
        Expression tLeft,
        Expression tRight,
        Expression cLeft,
        Expression cRight,
        bool negated,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        out Expression callExpr)
    {
        callExpr = null!;
        var bindings = new MatchBindings();
        Expression? receiver = null;
        var recvThis = false;

        Expression tl, tr, cl, cr;
        if (!negated)
        {
            tl = tLeft;
            tr = tRight;
            cl = Unparen(cLeft);
            cr = Unparen(cRight);
        }
        else
        {
            if (!StripNegationForDeMorgan(tLeft, cLeft, out tl, out cl)) return false;
            if (!StripNegationForDeMorgan(tRight, cRight, out tr, out cr)) return false;
        }

        if (!MatchExpr(tl, cl, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!MatchExpr(tr, cr, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: true))
            return false;
        if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression!, bindings))
            return false;

        var built = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;
        callExpr = built;
        return true;
    }

    private static bool StripNegationForDeMorgan(Expression tExpr, Expression cExpr, out Expression effectiveT, out Expression effectiveC)
    {
        if (StripOuterNot(cExpr) is { } cInner)
        {
            effectiveT = tExpr;
            effectiveC = cInner;
            return true;
        }
        if (StripOuterNot(tExpr) is { } tInner)
        {
            effectiveT = tInner;
            effectiveC = Unparen(cExpr);
            return true;
        }
        effectiveT = null!;
        effectiveC = null!;
        return false;
    }

    private static void ReplaceChainPair(BinaryOperatorExpression root, ref List<Expression> chain, int pairIdx, Expression replacement)
    {
        var updated = new List<Expression>(chain.Count - 1);
        for (var i = 0; i < chain.Count; i++)
        {
            if (i == pairIdx)
            {
                updated.Add(replacement);
                i++; // skip pairIdx + 1
            }
            else
            {
                updated.Add(chain[i].Detach());
            }
        }
        var rebuilt = updated[0];
        for (var i = 1; i < updated.Count; i++)
            rebuilt = new BinaryOperatorExpression(rebuilt, root.Operator, updated[i]);
        root.ReplaceWith(rebuilt);
        chain = updated;
    }

    private static Expression? StripOuterNot(Expression e)
    {
        e = Unparen(e);
        if (e is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u)
            return Unparen(u.Expression);
        return null;
    }

    private static void FlattenLogicChain(Expression e, BinaryOperatorType op, List<Expression> dest)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        if (e is BinaryOperatorExpression b && b.Operator == op)
        {
            FlattenLogicChain(b.Left, op, dest);
            FlattenLogicChain(b.Right, op, dest);
            return;
        }
        dest.Add(e);
    }

    // ------------------------------------------------------------------ statement-sequence outlining

    private static bool OutlineStatements(BlockStatement body, List<CalleeTemplate> templates, CallerContext caller)
    {
        var changed = false;
        // Collect deepest blocks first (bottom-up outlining).
        var blocks = new List<BlockStatement> { body };
        AstWalk.CollectInto(body, blocks);
        blocks.Reverse();

        foreach (var block in blocks)
        {
            if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;

            var blockProgress = true;
            while (blockProgress)
            {
                blockProgress = false;
                var stmts = block.Statements.ToList();
                var aliases = BuildBlockAliasMap(block, caller);

                // First: try matching single-if trailing conjunct split (`if (A && !bullySeen) { body }` -> `if (A) { TargetBully(); }`)
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is IfElseStatement { FalseStatement.IsNull: true } ifs
                        && TrySplitIfTailConjunctMatch(ifs, templates, caller, aliases, stmts, i, out var rewrittenIf))
                    {
                        ifs.ReplaceWith(rewrittenIf);
                        blockProgress = true;
                        changed = true;
                        break;
                    }
                }
                if (blockProgress) continue;

                // Second: match contiguous runs of normalized statements starting at each index `i`.
                for (var i = 0; i < stmts.Count; i++)
                {
                    foreach (var tmpl in templates)
                    {
                        if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count == 0) continue;

                        if (TryMatchStatementRun(block, stmts, i, tmpl, caller, aliases, out var endIdx, out var callStmt))
                        {
                            block.Statements.InsertBefore(stmts[i], callStmt);
                            for (var r = i; r <= endIdx; r++)
                                stmts[r].Remove();
                            blockProgress = true;
                            changed = true;
                            break;
                        }
                    }
                    if (blockProgress) break;
                }
            }
        }
        return changed;
    }

    private static bool TrySplitIfTailConjunctMatch(
        IfElseStatement callerIf,
        List<CalleeTemplate> templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        List<Statement> stmts,
        int stmtIdx,
        out Statement rewrittenIf)
    {
        rewrittenIf = null!;
        if (Unparen(callerIf.Condition) is not BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.BitwiseAnd } andCond)
            return false;

        var prefixCond = Unparen(andCond.Left);
        var tailCond = Unparen(andCond.Right);
        if (andCond.Operator == BinaryOperatorType.BitwiseAnd && HasSideEffects(tailCond))
            return false;
        var synthIf = new IfElseStatement(tailCond.Clone(), (Statement)callerIf.TrueStatement.Clone());

        foreach (var tmpl in templates)
        {
            if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count != 1) continue;
            if (tmpl.Statements[0] is not IfElseStatement { FalseStatement.IsNull: true }) continue;

            var bindings = new MatchBindings();
            Expression? receiver = null;
            var recvThis = false;
            var tempAliases = new Dictionary<string, Expression>(aliases, StringComparer.Ordinal);
            var ctx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, stmtIdx, stmtIdx);
            if (!MatchStatement(tmpl.Statements[0], synthIf, ctx, ref receiver, ref recvThis))
                continue;
            if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
                continue;
            if (!ValidateStatementArgBindings(tmpl, bindings))
                continue;

            var callStmt = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
            if (callStmt is null) continue;

            rewrittenIf = new IfElseStatement(prefixCond.Clone(), new BlockStatement { Statements = { callStmt } });
            return true;
        }
        return false;
    }

    private static bool TryMatchStatementRun(
        BlockStatement block,
        List<Statement> stmts,
        int startIdx,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> baseAliases,
        out int endIdx,
        out Statement callStmt)
    {
        endIdx = -1;
        callStmt = null!;

        var tStmts = tmpl.Statements;
        if (startIdx + tStmts.Count > stmts.Count) return false;

        var bindings = new MatchBindings();
        var tempAliases = new Dictionary<string, Expression>(baseAliases, StringComparer.Ordinal);
        Expression? receiver = null;
        var recvThis = false;

        var cIdx = startIdx;
        var tIdx = 0;
        var skippedAliases = new List<(string LocalName, int StmtIdx)>();

        while (tIdx < tStmts.Count)
        {
            if (cIdx >= stmts.Count) return false;

            // Allow skipping harmless single-use alias declarations or single-use dead spill assignments inside a run,
            // as long as the assigned variable isn't read after the run.
            if (TryConsumeInRunAlias(stmts, block, cIdx, tempAliases, caller, out var aliasLocal, out var aliasRhs))
            {
                // First try matching directly WITHOUT skipping (e.g. if the template itself declares a local like `AudioClip audioClip = audioQueue[i]`).
                var probeBindings = bindings.Clone();
                var probeReceiver = receiver;
                var probeRecvThis = recvThis;
                var probeCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), probeBindings, stmts, startIdx, cIdx);
                if (!MatchStatement(tStmts[tIdx], stmts[cIdx], probeCtx, ref probeReceiver, ref probeRecvThis))
                {
                    tempAliases[aliasLocal] = aliasRhs;
                    skippedAliases.Add((aliasLocal, cIdx));
                    cIdx++;
                    continue;
                }
            }

            // Try 2-statement adjacent independent field assignment swap (`a.f1 = e1; a.f2 = e2;` <-> `a.f2 = e2; a.f1 = e1;`).
            if (tIdx + 1 < tStmts.Count && cIdx + 1 < stmts.Count
                && AreSwappableFieldAssigns(tStmts[tIdx], tStmts[tIdx + 1])
                && AreSwappableFieldAssigns(stmts[cIdx], stmts[cIdx + 1]))
            {
                var swapBindings = bindings.Clone();
                var swapReceiver = receiver;
                var swapRecvThis = recvThis;
                var swapCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), swapBindings, stmts, startIdx, cIdx + 1);
                if (MatchStatement(tStmts[tIdx], stmts[cIdx + 1], swapCtx, ref swapReceiver, ref swapRecvThis)
                    && MatchStatement(tStmts[tIdx + 1], stmts[cIdx], swapCtx, ref swapReceiver, ref swapRecvThis))
                {
                    bindings = swapBindings;
                    receiver = swapReceiver;
                    recvThis = swapRecvThis;
                    tIdx += 2;
                    cIdx += 2;
                    continue;
                }
            }

            // Try normalized embedded-assign condition split (`if ((x = rhs) op k)` -> `x = rhs; if (x op k)`).
            if (stmts[cIdx] is IfElseStatement callerIf && tIdx + 1 < tStmts.Count)
            {
                var norm = new List<Statement>();
                TemplateExtractor.NormalizeStatementInto((Statement)callerIf.Clone(), norm);
                if (norm.Count == 2)
                {
                    var normBindings = bindings.Clone();
                    var normReceiver = receiver;
                    var normRecvThis = recvThis;
                    var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx);
                    if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                        && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                    {
                        bindings = normBindings;
                        receiver = normReceiver;
                        recvThis = normRecvThis;
                        tIdx += 2;
                        cIdx++;
                        continue;
                    }
                }
            }

            // Normal 1:1 statement match (including single-stmt normalized `T x = (a = b);`).
            var matchCtx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, startIdx, cIdx);
            if (!MatchStatement(tStmts[tIdx], stmts[cIdx], matchCtx, ref receiver, ref recvThis))
            {
                if (stmts[cIdx] is VariableDeclarationStatement)
                {
                    var norm = new List<Statement>();
                    TemplateExtractor.NormalizeStatementInto((Statement)stmts[cIdx].Clone(), norm);
                    if (norm.Count == 2 && tIdx + 1 < tStmts.Count)
                    {
                        var normBindings = bindings.Clone();
                        var normReceiver = receiver;
                        var normRecvThis = recvThis;
                        var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx);
                        if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                            && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                        {
                            bindings = normBindings;
                            receiver = normReceiver;
                            recvThis = normRecvThis;
                            tIdx += 2;
                            cIdx++;
                            continue;
                        }
                    }
                }
                return false;
            }

            tIdx++;
            cIdx++;
        }

        var lastIdx = cIdx - 1;
        // Verify no skipped local assignment inside the matched run is read anywhere after `lastIdx` in `block` without overwrite,
        // nor referenced un-inlined in the captured call receiver or arguments.
        foreach (var (aliasName, _) in skippedAliases)
        {
            if (HasReadAfter(stmts, lastIdx + 1, aliasName))
                return false;
            if (receiver is not null && ReferencesIdentifier(receiver, aliasName))
                return false;
            foreach (var arg in bindings.Args.Values)
            {
                if (ReferencesIdentifier(arg, aliasName))
                    return false;
            }
        }

        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
            return false;
        if (!ValidateStatementArgBindings(tmpl, bindings))
            return false;

        var built = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;

        endIdx = lastIdx;
        callStmt = built;
        return true;
    }

    private static bool TryConsumeInRunAlias(
        List<Statement> stmts,
        BlockStatement block,
        int idx,
        Dictionary<string, Expression> tempAliases,
        CallerContext caller,
        out string localName,
        out Expression rhs)
    {
        localName = "";
        rhs = null!;

        if (stmts[idx] is VariableDeclarationStatement { Variables.Count: 1 } vds
            && vds.Variables.Single() is { Initializer: { IsNull: false } init } v
            && !HasSideEffects(init)
            && !(vds.Type is ComposedType { HasRefSpecifier: true }))
        {
            localName = v.Name;
            rhs = ResolveThroughAliases(init, tempAliases);
            return caller.CallerLocalAndParamNames.Contains(localName) || !caller.OwnerMemberNames.Contains(localName);
        }

        if (stmts[idx] is ExpressionStatement
            {
                Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r }
            }
            && caller.CallerLocalAndParamNames.Contains(lhs.Identifier)
            && !HasSideEffects(r)
            && !(r is IdentifierExpression rid0 && rid0.Identifier == lhs.Identifier)
            && !AstWalk.HasAny(r, n => n is IdentifierExpression rid && rid.Identifier == lhs.Identifier))
        {
            localName = lhs.Identifier;
            rhs = ResolveThroughAliases(r, tempAliases);
            return true;
        }
        return false;
    }

    private static Expression ResolveThroughAliases(Expression expr, Dictionary<string, Expression> aliases)
    {
        var cur = expr;
        var depth = 0;
        while (depth++ < 6 && Unparen(cur) is IdentifierExpression id && aliases.TryGetValue(id.Identifier, out var aliased))
            cur = aliased;
        return cur;
    }

    private static bool AreSwappableFieldAssigns(Statement s1, Statement s2)
    {
        if (s1 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l1, Right: var r1 } })
            return false;
        if (s2 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l2, Right: var r2 } })
            return false;
        if (!IsSimpleFieldTarget(l1) || !IsSimpleFieldTarget(l2)) return false;
        if (HasSideEffects(r1) || HasSideEffects(r2)) return false;
        var f1 = l1 is MemberReferenceExpression m1 ? m1.MemberName : ((IdentifierExpression)l1).Identifier;
        var f2 = l2 is MemberReferenceExpression m2 ? m2.MemberName : ((IdentifierExpression)l2).Identifier;
        return !string.Equals(f1, f2, StringComparison.Ordinal);
    }

    private static bool IsSimpleFieldTarget(Expression e) =>
        e is IdentifierExpression or MemberReferenceExpression;

    // ------------------------------------------------------------------ AST pattern matching

    private sealed class MatchBindings
    {
        public readonly Dictionary<int, Expression> Args = new();
        public readonly Dictionary<string, string> LocalRenames = new(StringComparer.Ordinal);

        public MatchBindings Clone()
        {
            var c = new MatchBindings();
            foreach (var kv in Args) c.Args[kv.Key] = kv.Value;
            foreach (var kv in LocalRenames) c.LocalRenames[kv.Key] = kv.Value;
            return c;
        }
    }

    private sealed record MatchContext(
        CalleeTemplate Template,
        CallerContext Caller,
        Dictionary<string, Expression> Aliases,
        MatchBindings Bindings,
        List<Statement> CallerStmts,
        int StartIdx,
        int CurIdx);

    private static bool MatchStatement(
        Statement tStmt,
        Statement cStmt,
        MatchContext ctx,
        ref Expression? receiver,
        ref bool recvThis)
    {
        switch (tStmt, cStmt)
        {
            case (ExpressionStatement tes, ExpressionStatement ces):
                return MatchExpr(tes.Expression, ces.Expression, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (IfElseStatement tif, IfElseStatement cif):
                return MatchIf(tif, cif, ctx, ref receiver, ref recvThis);

            case (ForStatement tfor, ForStatement cfor):
                return MatchFor(tfor, cfor, ctx, ref receiver, ref recvThis);

            case (VariableDeclarationStatement tvd, VariableDeclarationStatement cvd)
                when tvd.Variables.Count == 1 && cvd.Variables.Count == 1:
                var tv = tvd.Variables.Single();
                var cv = cvd.Variables.Single();
                ctx.Bindings.LocalRenames[tv.Name] = cv.Name;
                if (tv.Initializer.IsNull != cv.Initializer.IsNull) return false;
                return tv.Initializer.IsNull || MatchExpr(tv.Initializer, cv.Initializer, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (BlockStatement tb, BlockStatement cb):
                return MatchBlock(tb, cb, ctx, ref receiver, ref recvThis);

            case (ReturnStatement tr, ReturnStatement cr):
                if (tr.Expression.IsNull != cr.Expression.IsNull) return false;
                return tr.Expression.IsNull || MatchExpr(tr.Expression, cr.Expression, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            default:
                return false;
        }
    }

    private static bool MatchIf(IfElseStatement tif, IfElseStatement cif, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        // Direct match (including both empty/null else).
        var saveBindings = ctx.Bindings.Clone();
        var saveRecv = receiver;
        var saveRecvThis = recvThis;
        if (MatchExpr(tif.Condition, cif.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis)
            && MatchStatementBranch(tif.TrueStatement, cif.TrueStatement, ctx, ref receiver, ref recvThis)
            && MatchStatementBranch(tif.FalseStatement, cif.FalseStatement, ctx, ref receiver, ref recvThis))
        {
            return true;
        }

        // Flatten nested `if (A) { if (B) { body } }` inside `cif` to match `if (A && B) { body }` in `tif`.
        ctx.Bindings.Args.Clear();
        foreach (var kv in saveBindings.Args) ctx.Bindings.Args[kv.Key] = kv.Value;
        ctx.Bindings.LocalRenames.Clear();
        foreach (var kv in saveBindings.LocalRenames) ctx.Bindings.LocalRenames[kv.Key] = kv.Value;
        receiver = saveRecv;
        recvThis = saveRecvThis;

        if (tif.FalseStatement.IsNull && cif.FalseStatement.IsNull
            && Unparen(tif.Condition) is BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd } tAnd
            && UnwrapSingleStmt(cif.TrueStatement) is IfElseStatement { FalseStatement.IsNull: true } nestedCif)
        {
            var tConjuncts = new List<Expression>();
            FlattenLogicChain(tAnd, BinaryOperatorType.ConditionalAnd, tConjuncts);
            var cConjuncts = new List<Expression>();
            var deepestBody = ExtractNestedIfChain(cif, cConjuncts);
            if (tConjuncts.Count == cConjuncts.Count)
            {
                for (var k = 0; k < tConjuncts.Count; k++)
                {
                    if (!MatchExpr(tConjuncts[k], cConjuncts[k], ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis))
                        return false;
                }
                return MatchStatementBranch(tif.TrueStatement, deepestBody, ctx, ref receiver, ref recvThis);
            }
        }

        return false;
    }

    private static Statement ExtractNestedIfChain(IfElseStatement root, List<Expression> conjuncts)
    {
        IfElseStatement cur = root;
        while (true)
        {
            FlattenLogicChain(cur.Condition, BinaryOperatorType.ConditionalAnd, conjuncts);
            if (cur.FalseStatement.IsNull && UnwrapSingleStmt(cur.TrueStatement) is IfElseStatement inner && inner.FalseStatement.IsNull)
            {
                cur = inner;
                continue;
            }
            return cur.TrueStatement;
        }
    }

    private static bool MatchFor(ForStatement tfor, ForStatement cfor, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        if (tfor.Initializers.Count != 1 || cfor.Initializers.Count != 1) return false;
        if (tfor.Iterators.Count != cfor.Iterators.Count) return false;
        if (!MatchStatement(tfor.Initializers.First(), cfor.Initializers.First(), ctx, ref receiver, ref recvThis))
            return false;
        if (!MatchExpr(tfor.Condition, cfor.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis))
            return false;
        for (var i = 0; i < tfor.Iterators.Count; i++)
        {
            if (!MatchStatement(tfor.Iterators.ElementAt(i), cfor.Iterators.ElementAt(i), ctx, ref receiver, ref recvThis))
                return false;
        }
        return MatchStatementBranch(tfor.EmbeddedStatement, cfor.EmbeddedStatement, ctx, ref receiver, ref recvThis);
    }

    private static bool MatchStatementBranch(Statement tBranch, Statement cBranch, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        if (tBranch.IsNull && cBranch.IsNull) return true;
        if (tBranch.IsNull || cBranch.IsNull) return false;
        var tb = tBranch is BlockStatement blkT ? blkT : new BlockStatement { Statements = { (Statement)tBranch.Clone() } };
        var cb = cBranch is BlockStatement blkC ? blkC : new BlockStatement { Statements = { (Statement)cBranch.Clone() } };
        return MatchBlock(tb, cb, ctx, ref receiver, ref recvThis);
    }

    private static bool MatchBlock(BlockStatement tb, BlockStatement cb, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        var tList = tb.Statements.ToList();
        var cList = cb.Statements.ToList();
        var localAliases = new Dictionary<string, Expression>(ctx.Aliases, StringComparer.Ordinal);
        foreach (var kv in BuildBlockAliasMap(cb, ctx.Caller))
            localAliases.TryAdd(kv.Key, kv.Value);

        var cIdx = 0;
        var tIdx = 0;
        var subCtx = ctx with { Aliases = localAliases, CallerStmts = cList };
        while (tIdx < tList.Count)
        {
            if (cIdx >= cList.Count) return false;
            if (TryConsumeInRunAlias(cList, cb, cIdx, localAliases, ctx.Caller, out var aName, out var aRhs))
            {
                var pB = ctx.Bindings.Clone();
                var pR = receiver;
                var pRT = recvThis;
                if (!MatchStatement(tList[tIdx], cList[cIdx], subCtx with { Bindings = pB }, ref pR, ref pRT))
                {
                    localAliases[aName] = aRhs;
                    cIdx++;
                    continue;
                }
            }
            if (tIdx + 1 < tList.Count && cIdx + 1 < cList.Count
                && AreSwappableFieldAssigns(tList[tIdx], tList[tIdx + 1])
                && AreSwappableFieldAssigns(cList[cIdx], cList[cIdx + 1]))
            {
                var sB = ctx.Bindings.Clone();
                var sR = receiver;
                var sRT = recvThis;
                if (MatchStatement(tList[tIdx], cList[cIdx + 1], subCtx with { Bindings = sB }, ref sR, ref sRT)
                    && MatchStatement(tList[tIdx + 1], cList[cIdx], subCtx with { Bindings = sB }, ref sR, ref sRT))
                {
                    ctx.Bindings.Args.Clear();
                    foreach (var kv in sB.Args) ctx.Bindings.Args[kv.Key] = kv.Value;
                    ctx.Bindings.LocalRenames.Clear();
                    foreach (var kv in sB.LocalRenames) ctx.Bindings.LocalRenames[kv.Key] = kv.Value;
                    receiver = sR;
                    recvThis = sRT;
                    tIdx += 2;
                    cIdx += 2;
                    continue;
                }
            }
            if (!MatchStatement(tList[tIdx], cList[cIdx], subCtx, ref receiver, ref recvThis))
                return false;
            tIdx++;
            cIdx++;
        }
        return cIdx == cList.Count;
    }

    private static bool MatchExpr(
        Expression tExpr,
        Expression cExpr,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBindings bindings,
        ref Expression? receiver,
        ref bool recvThis)
    {
        tExpr = Unparen(tExpr);
        cExpr = Unparen(cExpr);

        // Parameter slot binding (`tExpr` is parameter name, possibly inside `(int)param`).
        var tParamCheck = tExpr is CastExpression { Type: PrimitiveType { Keyword: "int" or "long" } } tIntCast
            && Unparen(tIntCast.Expression) is IdentifierExpression
            ? Unparen(tIntCast.Expression)
            : tExpr;

        if (tParamCheck is IdentifierExpression tId)
        {
            var paramIdx = FindParamIndex(tmpl, tId.Identifier);
            if (paramIdx >= 0)
            {
                // Resolve caller expression through aliases & lossless int cast.
                var resolvedC = UnwrapLosslessIntCast(ResolveThroughAliases(cExpr, aliases));
                return TryBindArg(tmpl, tmpl.Parameters[paramIdx], resolvedC, bindings, aliases);
            }
            if (bindings.LocalRenames.TryGetValue(tId.Identifier, out var renamed))
            {
                return cExpr is IdentifierExpression cId && cId.Identifier == renamed;
            }
        }

        // Unwrap lossless `(int)longVar` or redundant `(int)intField` on caller side if template expects un-cast expression.
        if (cExpr is CastExpression { Type: PrimitiveType { Keyword: "int" } } cCast
            && tExpr is not CastExpression)
        {
            var castInner = Unparen(cCast.Expression);
            if (castInner is IdentifierExpression cLongId && aliases.TryGetValue(cLongId.Identifier, out var longVal))
                cExpr = longVal;
            else
                cExpr = castInner;
        }
        else if (cExpr is IdentifierExpression cVarId && aliases.TryGetValue(cVarId.Identifier, out var varAlias))
        {
            // Keep `cVarId` if `tExpr` is a local rename; otherwise compare against aliased expression!
            if (tExpr is not IdentifierExpression tCheck || !bindings.LocalRenames.ContainsKey(tCheck.Identifier))
                cExpr = UnwrapLosslessIntCast(varAlias);
        }

        // Receiver member access: `this.member` in template vs `recv.member` or bare `member` (if same type) in caller.
        if (tExpr is MemberReferenceExpression { Target: ThisReferenceExpression } tThisMember)
        {
            return MatchReceiverMember(tThisMember.MemberName, cExpr, tmpl, caller, aliases, ref receiver, ref recvThis);
        }

        // Static declaring-type member access: `DeclType.member`.
        if (tExpr is MemberReferenceExpression { Target: TypeReferenceExpression } tStaticMember
            && cExpr is MemberReferenceExpression cStaticMember
            && tStaticMember.MemberName == cStaticMember.MemberName)
        {
            return TypesMatch(tStaticMember.Target.ToString(), cStaticMember.Target.ToString(), tmpl.DeclaringTypeName);
        }

        // Subtract(x, C) in caller <-> Add(ArgExpr, x) in template (e.g. `baldiAnger - 1f` <-> `value + baldiAnger`).
        if (tExpr is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } tAddForSub
            && cExpr is BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } cSub
            && IsNegatableConstant(cSub.Right, out var negatedConst))
        {
            var syntheticAdd = new BinaryOperatorExpression((Expression)cSub.Left.Clone(), BinaryOperatorType.Add, negatedConst);
            if (MatchBinary(tAddForSub, syntheticAdd, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                return true;
        }

        switch (tExpr, cExpr)
        {
            case (PrimitiveExpression tp, PrimitiveExpression cp):
                return PrimitivesEqual(tp.Value, cp.Value);

            case (ThisReferenceExpression, ThisReferenceExpression):
                return BindReceiver(new ThisReferenceExpression(), isThis: true, tmpl, caller, ref receiver, ref recvThis);

            case (TypeReferenceExpression tr, TypeReferenceExpression cr):
                return TypesMatch(tr.Type.ToString(), cr.Type.ToString(), tmpl.DeclaringTypeName);

            case (IdentifierExpression ti, IdentifierExpression ci):
                if (ti.Identifier == ci.Identifier) return true;
                return false;

            case (MemberReferenceExpression tm, MemberReferenceExpression cm):
                if (tm.MemberName != cm.MemberName) return false;
                if (tm.Target is ThisReferenceExpression)
                    return MatchReceiverMember(tm.MemberName, cm, tmpl, caller, aliases, ref receiver, ref recvThis);
                if (!MatchExpr(tm.Target, cm.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                return tm.TypeArguments.Count == cm.TypeArguments.Count;

            case (IndexerExpression tidx, IndexerExpression cidx):
                if (tidx.Arguments.Count != cidx.Arguments.Count) return false;
                if (!MatchExpr(tidx.Target, cidx.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                for (var i = 0; i < tidx.Arguments.Count; i++)
                    if (!MatchExpr(tidx.Arguments.ElementAt(i), cidx.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (BinaryOperatorExpression tb, BinaryOperatorExpression cb):
                return MatchBinary(tb, cb, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (UnaryOperatorExpression tu, UnaryOperatorExpression cu):
                if (tu.Operator == cu.Operator)
                    return MatchExpr(tu.Expression, cu.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);
                return false;

            case (AssignmentExpression ta, AssignmentExpression ca):
                return ta.Operator == ca.Operator
                    && MatchExpr(ta.Left, ca.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(ta.Right, ca.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (InvocationExpression tinv, InvocationExpression cinv):
                if (tinv.Arguments.Count != cinv.Arguments.Count) return false;
                if (!MatchExpr(tinv.Target, cinv.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                for (var i = 0; i < tinv.Arguments.Count; i++)
                    if (!MatchExpr(tinv.Arguments.ElementAt(i), cinv.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (ObjectCreateExpression toce, ObjectCreateExpression coce):
                if (toce.Type.ToString() != coce.Type.ToString() || toce.Arguments.Count != coce.Arguments.Count)
                    return false;
                for (var i = 0; i < toce.Arguments.Count; i++)
                    if (!MatchExpr(toce.Arguments.ElementAt(i), coce.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (NamedArgumentExpression tna, NamedArgumentExpression cna):
                return tna.Name == cna.Name && MatchExpr(tna.Expression, cna.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (NamedArgumentExpression tnaOnly, _):
                return MatchExpr(tnaOnly.Expression, cExpr, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (_, NamedArgumentExpression cnaOnly):
                return MatchExpr(tExpr, cnaOnly.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (CastExpression tcast, CastExpression ccast):
                return tcast.Type.ToString() == ccast.Type.ToString()
                    && MatchExpr(tcast.Expression, ccast.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            default:
                return false;
        }
    }

    private static bool MatchBinary(
        BinaryOperatorExpression tb,
        BinaryOperatorExpression cb,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBindings bindings,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (tb.Operator == cb.Operator)
        {
            var saved = bindings.Clone();
            var savedR = receiver;
            var savedRT = recvThis;
            if (MatchExpr(tb.Left, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                && MatchExpr(tb.Right, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                return true;

            if (IsCommutativeOrSymmetric(tb.Operator))
            {
                RestoreBindings(bindings, saved, out receiver, savedR, out recvThis, savedRT);
                if (MatchExpr(tb.Left, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(tb.Right, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return true;
            }
            return false;
        }

        // Flipped relational operators: `a >= b` <-> `b <= a`, `a > b` <-> `b < a`.
        if (FlipRelational(tb.Operator) == cb.Operator)
        {
            return MatchExpr(tb.Left, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                && MatchExpr(tb.Right, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);
        }

        return false;
    }

    private static bool MatchReceiverMember(
        string memberName,
        Expression cExpr,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (cExpr is MemberReferenceExpression cm && cm.MemberName == memberName)
        {
            var resolvedTarget = ResolveThroughAliases(cm.Target, aliases);
            var isThis = resolvedTarget is ThisReferenceExpression;
            return BindReceiver(resolvedTarget, isThis, tmpl, caller, ref receiver, ref recvThis);
        }
        // Inside the same declaring class (or derived class), bare `memberName` refers to `this.memberName`.
        if (cExpr is IdentifierExpression cid && cid.Identifier == memberName
            && !caller.CallerLocalAndParamNames.Contains(memberName)
            && IsCallerSameOrDerivedOf(tmpl, caller))
        {
            return BindReceiver(new ThisReferenceExpression(), isThis: true, tmpl, caller, ref receiver, ref recvThis);
        }
        return false;
    }

    private static bool BindReceiver(
        Expression candidate,
        bool isThis,
        CalleeTemplate tmpl,
        CallerContext caller,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (isThis && !IsCallerSameOrDerivedOf(tmpl, caller))
            return false;
        if (!isThis && !ReceiverHasCompatibleType(candidate, tmpl, caller))
            return false;

        if (receiver is null)
        {
            receiver = candidate;
            recvThis = isThis;
            return true;
        }
        if (recvThis && isThis) return true;
        if (recvThis != isThis) return false;
        return ExpressionsStructurallyEqual(receiver, candidate);
    }

    private static bool ReceiverHasCompatibleType(Expression candidate, CalleeTemplate tmpl, CallerContext caller)
    {
        var candType = candidate.Annotation<ResolveResult>()?.Type;
        if (candType is null && candidate is IdentifierExpression id && caller.OwnerTypeDef is not null)
        {
            var field = caller.OwnerTypeDef.GetFields(f => f.Name == id.Identifier).FirstOrDefault();
            candType = field?.Type;
        }
        if (candType is null && candidate is MemberReferenceExpression mr)
        {
            candType = mr.Annotation<MemberResolveResult>()?.Member.ReturnType;
        }
        if (candType is null)
        {
            // Conservative syntax fallback when caller has type `SimpleType` matching `DeclaringTypeName`.
            if (candidate is InvocationExpression { Target: MemberReferenceExpression { MemberName: "GetComponent" } m }
                && m.TypeArguments.FirstOrDefault() is { } ta)
                return TypesMatch(ta.ToString(), tmpl.DeclaringTypeFullName, tmpl.DeclaringTypeName);
            if (candidate is MemberReferenceExpression { Target: TypeReferenceExpression { Type: SimpleType { Identifier: "Singleton" } st }, MemberName: "Instance" }
                && st.TypeArguments.FirstOrDefault() is { } sArg)
                return TypesMatch(sArg.ToString(), tmpl.DeclaringTypeFullName, tmpl.DeclaringTypeName);
            return false;
        }
        if (string.Equals(candType.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal))
            return true;
        if (candType.GetDefinition() is { } def)
            return def.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal));
        return false;
    }

    private static bool TryBindArg(
        CalleeTemplate tmpl,
        TemplateParam param,
        Expression argExpr,
        MatchBindings bindings,
        Dictionary<string, Expression> aliases)
    {
        if (!IsArgTypeCompatible(param, argExpr))
            return false;

        if (bindings.Args.TryGetValue(param.Index, out var existing))
        {
            if (ArgsStructurallyEqual(param, existing, argExpr))
                return true;
            return false;
        }

        bindings.Args[param.Index] = argExpr;
        return true;
    }

    private static bool ArgsStructurallyEqual(TemplateParam param, Expression a, Expression b)
    {
        if (ExpressionsStructurallyEqual(a, b))
            return true;
        if (param.IsEnum && param.EnumNames is not null)
        {
            if (TryGetEnumConstantName(param, a, out var nameA) && TryGetEnumConstantName(param, b, out var nameB))
                return string.Equals(nameA, nameB, StringComparison.Ordinal);
        }
        return false;
    }

    private static bool TryGetEnumConstantName(TemplateParam param, Expression expr, out string memberName)
    {
        expr = Unparen(expr);
        if (expr is MemberReferenceExpression mr && TypesMatch(mr.Target.ToString(), param.TypeFullName, param.ShortTypeName))
        {
            memberName = mr.MemberName;
            return true;
        }
        if (TryGetIntConstant(expr, out var val) && param.EnumNames!.TryGetValue(val, out var resolved))
        {
            memberName = resolved;
            return true;
        }
        memberName = "";
        return false;
    }

    private static bool IsArgTypeCompatible(TemplateParam param, Expression argExpr)
    {
        if (param.IsEnum)
        {
            if (TryGetIntConstant(argExpr, out _)) return true;
            var resolved = argExpr.Annotation<ResolveResult>()?.Type;
            return resolved is not null && string.Equals(resolved.FullName, param.TypeFullName, StringComparison.Ordinal);
        }

        var t = argExpr.Annotation<ResolveResult>()?.Type;
        if (t is null)
        {
            if (argExpr is PrimitiveExpression pe)
            {
                return param.TypeFullName switch
                {
                    "System.Single" => pe.Value is float or int or double,
                    "System.Double" => pe.Value is double or float or int or long,
                    "System.Int32" => pe.Value is int,
                    "System.String" => pe.Value is string,
                    "System.Boolean" => pe.Value is bool,
                    _ => true,
                };
            }
            if (argExpr is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus, Expression: PrimitiveExpression })
                return param.TypeFullName is "System.Single" or "System.Double" or "System.Int32" or "System.Int64";
            return true;
        }

        if (string.Equals(t.FullName, param.TypeFullName, StringComparison.Ordinal))
            return true;
        if (param.TypeFullName is "System.Single" or "System.Double"
            && t.FullName is "System.Int32" or "System.Single" or "System.Double" or "System.Int64")
            return true;
        if (param.TypeFullName == "System.Object")
            return true;
        if (t.GetDefinition() is { } def && def.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, param.TypeFullName, StringComparison.Ordinal)))
            return true;
        return false;
    }

    // ------------------------------------------------------------------ soundness & guards

    private static bool CheckAccessibilityAndThreshold(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        bool isExpr)
    {
        var isSameType = IsCallerSameType(tmpl, caller);
        var isDerived = IsCallerSameOrDerivedOf(tmpl, caller);

        var accessible = tmpl.Accessibility switch
        {
            Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal => true,
            Accessibility.Protected => isDerived,
            Accessibility.Private => isSameType,
            _ => isSameType,
        };
        if (!accessible) return false;

        if (!tmpl.IsStatic && receiver is null && !recvThis)
            return false;

        // Same-type cycle guard & minimum-weight threshold.
        if (isSameType && (recvThis || receiver is ThisReferenceExpression))
        {
            if (caller.CallerTotalStmtCount > 0 && !isExpr)
            {
                // Allow outlining ONLY when strictly smaller than the caller body (prevents mutual/self rewriting).
                if (tmpl.TotalStatements > caller.CallerTotalStmtCount) return false;
                if (tmpl.TotalStatements == caller.CallerTotalStmtCount && tmpl.Weight >= caller.CallerWeight)
                    return false;
            }

            if (isExpr)
                return tmpl.PureReturnExpression is not MemberReferenceExpression { Target: ThisReferenceExpression };

            // For same-class (`this`) statement calls, require >= 2 statements, control-flow stmt, or non-trivial compound 0-arg helper (`UpdateItemName()`).
            return tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow || (tmpl.Parameters.Count == 0 && tmpl.HasCompoundSingleStatement);
        }

        // Cross-class thresholds:
        if (isExpr)
            return tmpl.AccessesPrivateMembers || tmpl.Weight >= 6;

        if (tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow)
            return true;

        return tmpl.AccessesPrivateMembers || tmpl.IsUniquePublicZeroArgConstantSetter;
    }

    private static bool ValidateStatementArgBindings(CalleeTemplate tmpl, MatchBindings bindings)
    {
        if (tmpl.Parameters.Count == 0) return true;
        foreach (var p in tmpl.Parameters)
        {
            if (tmpl.FixedBoolArgs is not null && tmpl.FixedBoolArgs.ContainsKey(p.Index))
                continue;
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;

            if (HasSideEffects(boundExpr))
            {
                var count = CountTemplateParamUses(tmpl.Statements, p.Name);
                if (count != 1) return false;
                if (!IsFirstSideEffectInStatements(tmpl.Statements, p.Name)) return false;
            }
        }
        return true;
    }

    private static bool ValidateArgumentBindings(CalleeTemplate tmpl, Expression bodyExpr, MatchBindings bindings)
    {
        foreach (var p in tmpl.Parameters)
        {
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;
            if (HasSideEffects(boundExpr) && CountIdentifierOccurrences(bodyExpr, p.Name) != 1)
                return false;
        }
        return true;
    }

    private static int CountTemplateParamUses(IReadOnlyList<Statement> stmts, string paramName)
    {
        var count = 0;
        foreach (var s in stmts) count += CountIdentifierOccurrences(s, paramName);
        return count;
    }

    private static int CountIdentifierOccurrences(AstNode root, string name)
    {
        var c = 0;
        if (root is IdentifierExpression rootId && rootId.Identifier == name)
            c++;
        AstWalk.Visit<IdentifierExpression>(root, id =>
        {
            if (id.Identifier == name && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id))
                c++;
        });
        return c;
    }

    private static bool IsFirstSideEffectInStatements(IReadOnlyList<Statement> stmts, string paramName)
    {
        var sawEarlierEffect = false;
        foreach (var s in stmts)
        {
            var stack = new Stack<AstNode>();
            stack.Push(s);
            while (stack.Count > 0)
            {
                var n = stack.Pop();
                if (n is IdentifierExpression id && id.Identifier == paramName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == paramName && mr.Target != id))
                    return !sawEarlierEffect;
                if (n is AssignmentExpression or InvocationExpression or ObjectCreateExpression
                    || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                    sawEarlierEffect = true;
                var ch = n.LastChild;
                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
            }
        }
        return !sawEarlierEffect;
    }

    private static Statement? BuildCallStatement(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        var expr = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        return expr is null ? null : new ExpressionStatement(expr);
    }

    private static Expression? BuildCallOrPropertyExpr(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        Expression target;
        if (tmpl.IsStatic)
        {
            target = new MemberReferenceExpression(new TypeReferenceExpression(ParseAstType(tmpl.DeclaringTypeName)), tmpl.Name);
        }
        else if (recvThis || receiver is ThisReferenceExpression)
        {
            target = tmpl.IsPropertyGetter
                ? new IdentifierExpression(tmpl.Name)
                : new IdentifierExpression(tmpl.Name);
        }
        else if (receiver is not null)
        {
            target = new MemberReferenceExpression((Expression)receiver.Clone(), tmpl.Name);
        }
        else
        {
            return null;
        }

        if (tmpl.IsPropertyGetter)
            return target;

        var args = new Expression[tmpl.Parameters.Count];
        for (var i = 0; i < tmpl.Parameters.Count; i++)
        {
            var p = tmpl.Parameters[i];
            if (tmpl.FixedBoolArgs is not null && tmpl.FixedBoolArgs.TryGetValue(p.Index, out var fixedVal))
            {
                args[i] = new PrimitiveExpression(fixedVal);
                continue;
            }
            if (!bindings.Args.TryGetValue(p.Index, out var arg))
                return null;
            args[i] = FormatArgExpression(p, arg);
        }

        var inv = new InvocationExpression(target);
        foreach (var a in args) inv.Arguments.Add(a);
        return inv;
    }

    private static Expression FormatArgExpression(TemplateParam param, Expression bound)
    {
        var clone = (Expression)bound.Clone();
        if (param.IsEnum && TryGetIntConstant(clone, out var enumVal))
        {
            if (param.EnumNames is not null && param.EnumNames.TryGetValue(enumVal, out var memberName))
                return new MemberReferenceExpression(new IdentifierExpression(param.ShortTypeName), memberName);
            return new CastExpression(ParseAstType(param.ShortTypeName), new PrimitiveExpression((int)enumVal));
        }
        return clone;
    }

    // ------------------------------------------------------------------ alias & utility helpers

    private static Dictionary<string, Expression> BuildBlockAliasMap(BlockStatement block, CallerContext caller)
    {
        var raw = new Dictionary<string, Expression>(StringComparer.Ordinal);
        var mutatedVars = new HashSet<string>(StringComparer.Ordinal);

        AstWalk.ForEachNode(block, n =>
        {
            if (n is AssignmentExpression a && a.Left is IdentifierExpression lid)
                mutatedVars.Add(lid.Identifier);
            else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                mutatedVars.Add(did.Identifier);
            else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                && u.Expression is IdentifierExpression uid)
                mutatedVars.Add(uid.Identifier);
        });

        foreach (var s in block.Statements)
        {
            if (s is VariableDeclarationStatement { Variables.Count: 1 } vd
                && vd.Variables.Single() is { Initializer: { IsNull: false } init } v
                && init is not DefaultValueExpression
                && !mutatedVars.Contains(v.Name)
                && !(vd.Type is ComposedType { HasRefSpecifier: true })
                && !HasSideEffects(init))
            {
                raw[v.Name] = init;
            }
        }

        // Also capture converging `if / else if / else { ... return; }` invariant local assignments (e.g. `PrincipalScript.CorrectPlayer`).
        foreach (var s in block.Statements)
        {
            if (s is IfElseStatement ifs)
                CollectBranchInvariantAliases(ifs, mutatedVars, raw);
        }

        return raw;
    }

    private static void CollectBranchInvariantAliases(
        IfElseStatement ifs,
        HashSet<string> mutatedVars,
        Dictionary<string, Expression> dest)
    {
        var branchMaps = new List<Dictionary<string, Expression>>();
        IfElseStatement? cur = ifs;
        while (cur is not null)
        {
            if (CollectDirectAssignsIfNotTerminating(cur.TrueStatement, out var tbMap))
                branchMaps.Add(tbMap);

            if (cur.FalseStatement is IfElseStatement nextIf)
            {
                cur = nextIf;
                continue;
            }
            if (!cur.FalseStatement.IsNull && CollectDirectAssignsIfNotTerminating(cur.FalseStatement, out var fbMap))
                branchMaps.Add(fbMap);
            break;
        }
        if (branchMaps.Count < 2) return;

        foreach (var (name, expr) in branchMaps[0])
        {
            if (dest.ContainsKey(name)) continue;
            if (branchMaps.Skip(1).All(m => m.TryGetValue(name, out var other) && ExpressionsStructurallyEqual(expr, other)))
                dest[name] = expr;
        }
    }

    private static bool CollectDirectAssignsIfNotTerminating(Statement branch, out Dictionary<string, Expression> assigns)
    {
        assigns = new Dictionary<string, Expression>(StringComparer.Ordinal);
        var stmts = branch is BlockStatement b ? b.Statements.ToList() : [branch];
        if (stmts.Count > 0 && stmts[^1] is ReturnStatement or ThrowStatement)
            return false; // terminating branch does not reach statements after the if-else
        foreach (var s in stmts)
        {
            if (s is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r } }
                && !HasSideEffects(r))
            {
                assigns[lhs.Identifier] = r;
            }
        }
        return assigns.Count > 0;
    }

    private static bool IsSameCallee(CalleeTemplate tmpl, CallerContext caller)
    {
        if (!IsCallerSameType(tmpl, caller)) return false;
        if (string.Equals(tmpl.CalleeSignatureKey, caller.SignatureKey, StringComparison.Ordinal))
            return true;
        if (!string.Equals(tmpl.Name, caller.MethodName, StringComparison.Ordinal)
            || tmpl.IsPropertyGetter != caller.IsPropertyGetter
            || tmpl.Parameters.Count != caller.ParamShortTypes.Count)
            return false;
        for (var i = 0; i < tmpl.Parameters.Count; i++)
        {
            if (!string.Equals(tmpl.Parameters[i].ShortTypeName, caller.ParamShortTypes[i], StringComparison.Ordinal))
                return false;
        }
        return true;
    }

    private static bool IsCallerSameType(CalleeTemplate tmpl, CallerContext caller) =>
        string.Equals(tmpl.DeclaringTypeFullName, caller.TypeFullName, StringComparison.Ordinal);

    private static bool IsCallerSameOrDerivedOf(CalleeTemplate tmpl, CallerContext caller) =>
        IsCallerSameType(tmpl, caller)
        || (caller.OwnerTypeDef?.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal)) == true);

    private static HashSet<string> CollectDeclaredMemberNames(TypeDeclaration? td, ITypeDefinition? def)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (td is not null)
        {
            foreach (var m in td.Members)
            {
                if (m is FieldDeclaration fd) foreach (var v in fd.Variables) set.Add(v.Name);
                else if (m is PropertyDeclaration pd) set.Add(pd.Name);
                else if (m is MethodDeclaration md) set.Add(md.Name);
            }
        }
        if (def is not null)
        {
            foreach (var mem in def.GetMembers()) set.Add(mem.Name);
        }
        return set;
    }

    private static HashSet<string> CollectLocalNames(BlockStatement body, IReadOnlyList<string> paramNames)
    {
        var set = new HashSet<string>(paramNames, StringComparer.Ordinal);
        AstWalk.Visit<VariableInitializer>(body, vi => set.Add(vi.Name));
        return set;
    }

    private static bool HasReadAfter(List<Statement> stmts, int startIdx, string name)
    {
        for (var i = startIdx; i < stmts.Count; i++)
        {
            if (stmts[i] is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var rhs } }
                && lhs.Identifier == name && !AstWalk.HasAny(rhs, n => n is IdentifierExpression id && id.Identifier == name))
                return false;
            if (AstWalk.HasAny(stmts[i], n => n is IdentifierExpression id && id.Identifier == name))
                return true;
        }
        return false;
    }

    private static bool ReferencesIdentifier(Expression expr, string name) =>
        (expr is IdentifierExpression id0 && id0.Identifier == name)
        || AstWalk.HasAny(expr, n => n is IdentifierExpression id && id.Identifier == name
            && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id));

    private static bool HasSideEffects(Expression expr) =>
        AstWalk.HasAny(expr, static n =>
            n is InvocationExpression or ObjectCreateExpression or AssignmentExpression or DirectionExpression
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
        || expr is InvocationExpression or ObjectCreateExpression or AssignmentExpression or DirectionExpression
        || expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement };

    private static Expression UnwrapLosslessIntCast(Expression e) =>
        Unparen(e) is CastExpression { Type: PrimitiveType { Keyword: "int" } } ce ? Unparen(ce.Expression) : Unparen(e);

    private static Expression Unparen(Expression e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static Statement? UnwrapSingleStmt(Statement s) => s switch
    {
        BlockStatement { Statements.Count: 1 } b => b.Statements.Single(),
        BlockStatement => null,
        _ => s,
    };

    private static int FindParamIndex(CalleeTemplate tmpl, string name)
    {
        for (var i = 0; i < tmpl.Parameters.Count; i++)
            if (tmpl.Parameters[i].Name == name) return i;
        return -1;
    }

    private static bool IsCommutativeOrSymmetric(BinaryOperatorType op) => op is
        BinaryOperatorType.Add or BinaryOperatorType.Multiply
        or BinaryOperatorType.Equality or BinaryOperatorType.InEquality
        or BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr
        or BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr or BinaryOperatorType.ExclusiveOr;

    private static BinaryOperatorType? FlipRelational(BinaryOperatorType op) => op switch
    {
        BinaryOperatorType.LessThan => BinaryOperatorType.GreaterThan,
        BinaryOperatorType.LessThanOrEqual => BinaryOperatorType.GreaterThanOrEqual,
        BinaryOperatorType.GreaterThan => BinaryOperatorType.LessThan,
        BinaryOperatorType.GreaterThanOrEqual => BinaryOperatorType.LessThanOrEqual,
        _ => null,
    };

    private static bool IsNegatableConstant(Expression e, out Expression negated)
    {
        e = Unparen(e);
        negated = null!;
        switch (e)
        {
            case PrimitiveExpression { Value: float f }:
                negated = new PrimitiveExpression(-f);
                return true;
            case PrimitiveExpression { Value: double d }:
                negated = new PrimitiveExpression(-d);
                return true;
            case PrimitiveExpression { Value: int i }:
                negated = new PrimitiveExpression(-i);
                return true;
            default:
                return false;
        }
    }

    private static bool PrimitivesEqual(object? a, object? b)
    {
        if (Equals(a, b)) return true;
        if (a is int ia && b is long lb) return ia == lb;
        if (a is long la && b is int ib) return la == ib;
        if (a is float fa && b is double db) return Math.Abs(fa - db) < 1e-6;
        if (a is double da && b is float fb) return Math.Abs(da - fb) < 1e-6;
        return false;
    }

    private static bool TryGetIntConstant(Expression e, out long value)
    {
        e = Unparen(e);
        if (e is PrimitiveExpression { Value: int i }) { value = i; return true; }
        if (e is PrimitiveExpression { Value: uint u }) { value = u; return true; }
        if (e is PrimitiveExpression { Value: long l }) { value = l; return true; }
        value = 0;
        return false;
    }

    private static bool TypesMatch(string a, string b, string fallbackShort) =>
        string.Equals(a, b, StringComparison.Ordinal) || string.Equals(a, fallbackShort, StringComparison.Ordinal);

    private static bool ExpressionsStructurallyEqual(Expression a, Expression b) =>
        string.Equals(Unparen(a).ToString(), Unparen(b).ToString(), StringComparison.Ordinal);

    private static void RestoreBindings(
        MatchBindings target,
        MatchBindings snapshot,
        out Expression? recv,
        Expression? savedRecv,
        out bool recvThis,
        bool savedRecvThis)
    {
        target.Args.Clear();
        foreach (var kv in snapshot.Args) target.Args[kv.Key] = kv.Value;
        target.LocalRenames.Clear();
        foreach (var kv in snapshot.LocalRenames) target.LocalRenames[kv.Key] = kv.Value;
        recv = savedRecv;
        recvThis = savedRecvThis;
    }

    private static void AddSameAssemblyType(IType t, IModule? curModule, HashSet<string> dest)
    {
        if (t is ArrayType arr) t = arr.ElementType;
        if (t.GetDefinition() is { Kind: TypeKind.Class or TypeKind.Struct } def && !def.Name.Contains('<'))
        {
            if (curModule is null || ReferenceEquals(def.ParentModule, curModule))
                dest.Add(def.FullName);
        }
    }

    private static string GetTypeFullName(TypeDeclaration td)
    {
        var stack = new Stack<string>();
        for (AstNode? a = td; a is not null; a = a.Parent)
        {
            if (a is TypeDeclaration t) stack.Push(t.Name);
            else if (a is NamespaceDeclaration ns && !string.IsNullOrEmpty(ns.Name)) stack.Push(ns.Name);
        }
        return string.Join('.', stack);
    }

    private static AstType ParseAstType(string fullName)
    {
        var parts = fullName.Split('.');
        AstType cur = new SimpleType(parts[0]);
        for (var i = 1; i < parts.Length; i++)
            cur = new MemberType(cur, parts[i]);
        return cur;
    }

    private static string ExtractShortName(AstType t) => t switch
    {
        SimpleType st => st.Identifier,
        MemberType mt => mt.MemberName,
        PrimitiveType pt => pt.Keyword,
        _ => t.ToString(),
    };

    private static int CountBodyNodes(BlockStatement body)
    {
        var count = 1;
        AstWalk.ForEachNode(body, _ => count++);
        return count;
    }
}
