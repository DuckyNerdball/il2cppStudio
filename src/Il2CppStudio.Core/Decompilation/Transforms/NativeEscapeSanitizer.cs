using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Eliminates remaining native escape constructs (<c>NativeIntrinsics.Asm</c>, <c>NativeIntrinsics.Stmt</c>,
/// <c>out *(T*)...</c> stack-slot dereferences) so every generated method compiles cleanly in a safe C# context.
/// </summary>
internal static class NativeEscapeSanitizer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        if (!flags.HasNativeIntrinsics && !flags.HasPointerSyntax) return;
        var slot = 0;
        if (flags.HasPointerSyntax)
        {
            ReplacePointerDirections(tree, ref slot);
            SanitizePointerExpressions(tree, ref slot);
        }
        if (flags.HasNativeIntrinsics)
        {
            RemoveAsmStatements(tree);
            ReplaceInlineAsmCalls(tree);
        }
    }

    private static void ReplacePointerDirections(SyntaxTree tree, ref int slot)
    {
        foreach (var dir in tree.Descendants.OfType<DirectionExpression>().ToList())
        {
            if (Unwrap(dir.Expression) is not UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref) continue;
            if (Unwrap(deref.Expression) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ptrType }) continue;
            if (dir.Ancestors.OfType<Statement>().FirstOrDefault(s => s.Parent is BlockStatement) is not { } insertBefore) continue;

            AstType slotType = StripOnePointer(ptrType);
            var localName = $"_outSlot{++slot}";
            var decl = new VariableDeclarationStatement(slotType, localName, new DefaultValueExpression(slotType.Clone()));
            var methodBody = dir.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Body;
            if (methodBody is not null && !methodBody.IsNull && methodBody.Statements.FirstOrDefault() is { } firstStmt)
                methodBody.InsertChildBefore(firstStmt, decl, BlockStatement.StatementRole);
            else
                insertBefore.Parent!.InsertChildBefore(insertBefore, decl, BlockStatement.StatementRole);
            dir.Expression = new IdentifierExpression(localName);
        }
    }

    private static AstType StripOnePointer(ComposedType ptrType)
    {
        if (ptrType.PointerRank > 1 || ptrType.HasNullableSpecifier || ptrType.ArraySpecifiers.Any())
        {
            var ct = new ComposedType
            {
                BaseType = ptrType.BaseType.Clone(),
                HasNullableSpecifier = ptrType.HasNullableSpecifier,
                PointerRank = Math.Max(0, ptrType.PointerRank - 1),
            };
            foreach (var spec in ptrType.ArraySpecifiers) ct.ArraySpecifiers.Add((ArraySpecifier)spec.Clone());
            return ct;
        }
        return ptrType.BaseType.Clone();
    }

    private static void SanitizePointerExpressions(SyntaxTree tree, ref int slot)
    {
        foreach (var p in tree.Descendants.OfType<PointerReferenceExpression>().ToList())
        {
            if (p.Parent is null || Unwrap(p.Target) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ct } cast) continue;
            if (!IsAsmCall(Unwrap(cast.Expression), out var arg)) continue;
            if (arg is not null && arg.Contains("ThisStructExpr", StringComparison.Ordinal))
            {
                var rep = new MemberReferenceExpression(new ThisReferenceExpression(), p.MemberName);
                foreach (var ta in p.TypeArguments.ToList()) rep.TypeArguments.Add(ta.Detach());
                p.ReplaceWith(rep);
                continue;
            }
            if (p.Parent is AssignmentExpression a && a.Left == p && p.Ancestors.OfType<Statement>().FirstOrDefault(s => s.Parent is BlockStatement) is { } stmt)
            {
                var baseType = StripOnePointer(ct);
                var localName = $"_ptrSlot{++slot}";
                stmt.Parent!.InsertChildBefore(stmt, new VariableDeclarationStatement(baseType, localName, new DefaultValueExpression(baseType.Clone())), BlockStatement.StatementRole);
                var rep = new MemberReferenceExpression(new IdentifierExpression(localName), p.MemberName);
                foreach (var ta in p.TypeArguments.ToList()) rep.TypeArguments.Add(ta.Detach());
                p.ReplaceWith(rep);
                continue;
            }
            var rep2 = new MemberReferenceExpression(MakeReinterpret(StripOnePointer(ct), cast.Expression.Detach()), p.MemberName);
            foreach (var ta in p.TypeArguments.ToList()) rep2.TypeArguments.Add(ta.Detach());
            p.ReplaceWith(rep2);
        }

        foreach (var u in tree.Descendants.OfType<UnaryOperatorExpression>().Where(u => u.Operator == UnaryOperatorType.Dereference).ToList())
        {
            if (u.Parent is null || Unwrap(u.Expression) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ct } cast) continue;
            if (!IsAsmCall(Unwrap(cast.Expression), out _)) continue;
            if (u.Parent is AssignmentExpression a && a.Left == u && a.Parent is ExpressionStatement es)
            {
                if (a.Right is InvocationExpression or ObjectCreateExpression) a.ReplaceWith(a.Right.Detach());
                else es.Remove();
                continue;
            }
            if (IsMemberTarget(u))
                u.ReplaceWith(MakeReinterpret(StripOnePointer(ct), cast.Expression.Detach()));
            else
                u.ReplaceWith(new DefaultValueExpression(StripOnePointer(ct)));
        }
    }

    private static void RemoveAsmStatements(SyntaxTree tree)
    {
        foreach (var es in tree.Descendants.OfType<ExpressionStatement>().ToList())
        {
            if (es.Parent is null) continue;
            var inner = es.Expression is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } } da ? Unwrap(da.Right) : Unwrap(es.Expression);
            if (!IsAsmCall(inner, out var text)) continue;
            if (text?.StartsWith("unlifted-body: ", StringComparison.Ordinal) == true)
                es.Parent.InsertChildBefore(es, new Comment(" Il2CppStudio: " + text), Roles.Comment);
            es.Remove();
        }
    }

    private static void ReplaceInlineAsmCalls(SyntaxTree tree)
    {
        CollapseSpilledAsmReinterprets(tree);
        foreach (var inv in tree.Descendants.OfType<InvocationExpression>().ToList())
        {
            if (inv.Parent is null || !IsAsmCall(inv, out _)) continue;
            AstNode anchor = inv;
            while (anchor.Parent is ParenthesizedExpression paren) anchor = paren;
            // A token passed to CallNative is already a `long`: keeping it costs nothing and keeps the metadata item
            // (TypeInfo / MethodInfo / vtable entry) or the unmodelled instruction visible, instead of printing a
            // zero or a `default(T)` the program never produced.
            var reinterp = ReinterpretOf(anchor);
            if (IsCallNativeArgument(anchor) || (reinterp is not null && IsCallNativeArgument(reinterp))) continue;
            // A reinterpretation in receiver position stays visible as `Reinterpret<T>(Asm("…"))`: `default(T)`
            // there reads as a deliberate default local the program never produced, and erases which native
            // value the member access actually went through. The same shape in a value position still collapses.
            var enclosing = EnclosingReinterpret(inv);
            if (enclosing is not null && IsMemberTarget(enclosing)) continue;
            if (anchor.Ancestors.OfType<ReturnStatement>().FirstOrDefault() is { Parent: BlockStatement body } ret)
                body.InsertChildBefore(ret, new Comment(" Il2CppStudio: unrecovered native return value."), Roles.Comment);
            if (anchor.Parent is CastExpression cast)
            {
                if (cast.Type is not ComposedType { PointerRank: > 0 })
                {
                    // `(T)Asm("…")` cannot be a receiver (a long does not cast to a managed T), so the member
                    // target keeps the reinterpretation spelling instead of collapsing to `default(T)`.
                    if (IsMemberTarget(cast))
                        cast.ReplaceWith(MakeReinterpret(cast.Type.Clone(), inv.Detach()));
                    else
                        cast.ReplaceWith(new DefaultValueExpression(cast.Type.Clone()));
                }
                else
                    inv.ReplaceWith(new PrimitiveExpression(0L));
                continue;
            }
            if (anchor.Parent is InvocationExpression outerCall && outerCall.Target is MemberReferenceExpression { MemberName: "Reinterpret" } mre && mre.TypeArguments.Count == 1)
            {
                outerCall.ReplaceWith(new DefaultValueExpression(mre.TypeArguments.First().Clone()));
                continue;
            }
            inv.ReplaceWith(new PrimitiveExpression(0L));
        }
    }

    /// <summary>The <c>Reinterpret</c> invocation wrapping <paramref name="anchor"/>, when there is one.</summary>
    private static InvocationExpression? ReinterpretOf(AstNode anchor) =>
        anchor.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } outer ? outer : null;

    /// <summary>True when <paramref name="e"/> (through parentheses) is the target of a member access.</summary>
    private static bool IsMemberTarget(Expression e)
    {
        AstNode node = e;
        while (node.Parent is ParenthesizedExpression) node = node.Parent;
        return node.Parent is MemberReferenceExpression;
    }

    /// <summary>
    /// The <c>Reinterpret</c> invocation whose argument contains <paramref name="e"/> through casts and
    /// parentheses (a register read reaches the helper as <c>Reinterpret&lt;T&gt;((int)Asm(…))</c>), when there is one.
    /// </summary>
    private static InvocationExpression? EnclosingReinterpret(Expression e)
    {
        AstNode node = e;
        while (node.Parent is ParenthesizedExpression or CastExpression) node = node.Parent;
        return node.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } outer
            ? outer : null;
    }

    /// <summary><c>NativeIntrinsics.Reinterpret&lt;T&gt;(arg)</c> spelled the way the delegate repair builds it.</summary>
    private static InvocationExpression MakeReinterpret(AstType type, Expression arg)
    {
        var inv = new InvocationExpression(new MemberReferenceExpression(
            new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
            "Reinterpret", type));
        inv.Arguments.Add(arg);
        return inv;
    }

    /// <summary>True when the node is an argument of a <c>NativeIntrinsics.CallNative</c> call.</summary>
    private static bool IsCallNativeArgument(AstNode anchor) =>
        anchor.Parent is InvocationExpression call && call.Target is MemberReferenceExpression { MemberName: "CallNative" };

    private static void CollapseSpilledAsmReinterprets(SyntaxTree tree)
    {
        var candidates = new HashSet<(BlockStatement Body, string VarName)>();
        foreach (var inv in tree.Descendants.OfType<InvocationExpression>())
        {
            if (inv.Parent is null || !IsAsmCall(inv, out _)) continue;
            AstNode anchor = inv;
            while (anchor.Parent is ParenthesizedExpression paren) anchor = paren;
            string? varName = anchor.Parent switch
            {
                VariableInitializer vi when vi.Initializer == anchor => vi.Name,
                AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id } ae when ae.Right == anchor => id.Identifier,
                _ => null,
            };
            if (varName is null) continue;
            var body = anchor.Ancestors.OfType<EntityDeclaration>().Select(GetBody).FirstOrDefault(b => b is not null);
            if (body is not null) candidates.Add((body, varName));
        }

        foreach (var (body, varName) in candidates)
        {
            var decls = body.Descendants.OfType<VariableDeclarationStatement>()
                .Where(v => v.Variables.Any(vi => vi.Name == varName))
                .ToList();
            if (decls.Count == 0) continue;

            var valid = true;
            foreach (var decl in decls)
            {
                foreach (var vi in decl.Variables)
                {
                    if (vi.Name != varName || vi.Initializer.IsNull) continue;
                    var u = Unwrap(vi.Initializer);
                    if (!IsAsmCall(u, out _) && u is not DefaultValueExpression && u is not PrimitiveExpression { Value: 0 or 0L })
                    {
                        valid = false;
                        break;
                    }
                }
                if (!valid) break;
            }
            if (!valid) continue;

            var writesToRemove = new List<ExpressionStatement>();
            var readsToReplace = new List<(InvocationExpression Call, AstType TypeArg)>();
            foreach (var id in body.Descendants.OfType<IdentifierExpression>())
            {
                if (id.Identifier != varName || id.TypeArguments.Count > 0) continue;
                if (id.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } ae && ae.Left == id)
                {
                    var rhs = Unwrap(ae.Right);
                    if ((IsAsmCall(rhs, out _) || rhs is DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L })
                        && ae.Parent is ExpressionStatement es)
                    {
                        writesToRemove.Add(es);
                        continue;
                    }
                    valid = false;
                    break;
                }
                AstNode p = id;
                while (p.Parent is ParenthesizedExpression pe) p = pe;
                if (p.Parent is InvocationExpression outerCall
                    && outerCall.Arguments.Count == 1 && outerCall.Arguments.Single() == p
                    && outerCall.Target is MemberReferenceExpression { MemberName: "Reinterpret" } mre
                    && mre.TypeArguments.Count == 1 && IsNativeIntrinsicsTarget(mre.Target))
                {
                    // A read in receiver position keeps the spilled form (and its Asm provenance) rather than
                    // collapsing to `default(T)`; aborting the collapse leaves the declaration in place.
                    if (IsMemberTarget(outerCall)) { valid = false; break; }
                    readsToReplace.Add((outerCall, mre.TypeArguments.First()));
                    continue;
                }
                valid = false;
                break;
            }
            if (!valid || readsToReplace.Count == 0) continue;

            foreach (var (call, typeArg) in readsToReplace)
                if (call.Parent is not null)
                    call.ReplaceWith(new DefaultValueExpression(typeArg.Clone()));
            foreach (var es in writesToRemove)
                if (es.Parent is not null)
                    es.Remove();
            foreach (var decl in decls)
                if (decl.Parent is not null && decl.Variables.Count == 1)
                    decl.Remove();
        }
    }

    private static BlockStatement? GetBody(EntityDeclaration decl) => decl switch
    {
        MethodDeclaration m => m.Body.IsNull ? null : m.Body,
        ConstructorDeclaration c => c.Body.IsNull ? null : c.Body,
        Accessor a => a.Body.IsNull ? null : a.Body,
        _ => null,
    };

    internal static bool IsAsmCall(Expression e, out string? argText)
    {
        argText = null;
        if (e is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "Stmt" } mre } inv) return false;
        if (!IsNativeIntrinsicsTarget(mre.Target)) return false;
        argText = inv.Arguments.FirstOrDefault() is PrimitiveExpression p ? p.Value?.ToString() : inv.Arguments.FirstOrDefault()?.ToString();
        return true;
    }

    private static bool IsNativeIntrinsicsTarget(Expression t) => t switch
    {
        IdentifierExpression { Identifier: "NativeIntrinsics" } => true,
        TypeReferenceExpression { Type: SimpleType { Identifier: "NativeIntrinsics" } } => true,
        TypeReferenceExpression { Type: MemberType { MemberName: "NativeIntrinsics" } } => true,
        MemberReferenceExpression { MemberName: "NativeIntrinsics" } => true,
        _ => false,
    };

    private static Expression Unwrap(Expression e) => e is ParenthesizedExpression p ? Unwrap(p.Expression) : e;
}
