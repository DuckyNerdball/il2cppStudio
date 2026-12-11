using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Expression-level rewrites that turn lifted-but-unidiomatic constructs into compilable C#:
/// property/indexer sugar, implicit base ctor removal, dead-distance restoration, discard/native escape purging,
/// open generic placeholder cleanup, and delegate fallback annotations.
/// </summary>
public static class CompileFixups
{
    public static void Apply(SyntaxTree tree)
    {
        var flags = AstWalk.ScanFlags(tree);
        Apply(tree, in flags, null);
    }

    /// <param name="visibleInReference">
    /// Answers whether the compiled project can call a member directly, judged against the reference copies it
    /// compiles against. Without it, a member that the decompiler sees as private/internal in another assembly is
    /// replaced by a native call even though the publicized reference makes it callable.
    /// </param>
    internal static void Apply(SyntaxTree tree, in TreeFlags flags, Func<IMember, bool>? visibleInReference, ICompilation? compilation = null)
    {
        // ILSpy bridges an instantiation it could not resolve with (X<object>)(object)expr; that cast exists in no IL.
        BridgeCastRecovery.Apply(tree);
        // `new Thread(delegate { … })` is ambiguous between ThreadStart and ParameterizedThreadStart unless the
        // anonymous method spells its empty parameter list; ILSpy only omits it when the IL delegate had none.
        AstWalk.ForEachNode(tree, static n =>
        {
            if (n is AnonymousMethodExpression { HasParameterList: false, Parameters.Count: 0 } anon
                && anon.Parent is ObjectCreateExpression)
                anon.HasParameterList = true;
        });
        // Late pass: reconstructed inlined calls to an explicit interface implementation print as a bare member name.
        ExplicitCallQualifier.Apply(tree);
        // A state machine's back-pointer is often stored through the register that still held `this` after a call, so
        // the store prints against the call result: `SetupEmptyBackGround().__4__this = cardThumbButton`. The field
        // belongs to the machine, which is `this` here; assigning the same value again is what the IL did.
        AstWalk.ForEachNode(tree, static n =>
        {
            if (n is not AssignmentExpression { Left: MemberReferenceExpression { MemberName: "<>4__this" or "__4__this" } left }) return;
            if (left.Target is not (InvocationExpression or ObjectCreateExpression or IndexerExpression)) return;
            if (n.GetParent<TypeDeclaration>() is not { } owner) return;
            if (!owner.Members.OfType<FieldDeclaration>()
                .Any(f => f.Variables.Any(v => v.Name == left.MemberName))) return;
            left.Target = new ThisReferenceExpression();
        });
        var mrs = new List<MemberReferenceExpression>();
        var prs = flags.HasPointerSyntax ? new List<PointerReferenceExpression>() : null;
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is MemberReferenceExpression m && m.MemberName is "m_value" or "value__" or "Value" or "Slot")
                mrs.Add(m);
            else if (prs is not null && n is PointerReferenceExpression pr && pr.MemberName is "m_value" or "value__")
                prs.Add(pr);
        });

        foreach (var m in mrs)
        {
            if (m.Parent is null) continue;
            if (m.MemberName == "m_value" && IsPrimitive(m.Target)) { m.ReplaceWith(m.Target.Detach()); continue; }
            if (m.MemberName == "value__")
            {
                if (m.Parent is AssignmentExpression a && a.Left == m) m.ReplaceWith(m.Target.Detach());
                else m.ReplaceWith(new CastExpression(new PrimitiveType("int"), m.Target.Detach()));
                continue;
            }
            if (m.MemberName == "Value" && IsNonNullableValueTarget(m.Target)
                && m.Annotation<MemberResolveResult>()?.Member is not IField
                && m.Target.Annotation<ResolveResult>()?.Type is not TupleType)
            {
                m.ReplaceWith(m.Target.Detach());
                continue;
            }
            if (m.MemberName == "Slot" && UnwrapParens(m.Target) is CastExpression { Type: SimpleType { Identifier: "LocalDataStoreSlot" } } lds)
            {
                var listExpr = lds.Expression is CastExpression { Type: PrimitiveType { Keyword: "object" } } oc ? oc.Expression : lds.Expression;
                m.ReplaceWith(new MemberReferenceExpression(listExpr.Detach(), "Count"));
            }
        }

        if (prs is not null)
        {
            foreach (var pr in prs)
            {
                if (pr.Parent is null) continue;
                if (pr.MemberName == "m_value"
                    && UnwrapParens(pr.Target) is CastExpression { Type: ComposedType { BaseType: PrimitiveType pt, PointerRank: 1 } } pc)
                    pr.ReplaceWith(new CastExpression(pt.Clone(), pc.Expression.Detach()));
                else if (pr.MemberName == "value__")
                {
                    var inner = UnwrapParens(pr.Target) is CastExpression { Type: ComposedType { PointerRank: 1 } } pc2 ? pc2.Expression : pr.Target;
                    if (pr.Parent is AssignmentExpression pa && pa.Left == pr) pr.ReplaceWith(inner.Detach());
                    else pr.ReplaceWith(new CastExpression(new PrimitiveType("int"), inner.Detach()));
                }
            }
        }

        RewriteMemberCalls(tree);

        var eulerStmts = new List<ExpressionStatement>();
        var coroutineDecls = new List<VariableDeclarationStatement>();
        var distBlocks = new List<BlockStatement>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case ExpressionStatement { Expression: InvocationExpression { Target: MemberReferenceExpression { MemberName: "Euler", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } } } es:
                    eulerStmts.Add(es);
                    break;
                case VariableDeclarationStatement { Variables.Count: 1 } vds
                    when vds.Variables.FirstOrDefault() is { Initializer: ObjectCreateExpression { Type: MemberType } }:
                    coroutineDecls.Add(vds);
                    break;
                case BlockStatement bs when bs.Statements.Count >= 2:
                    distBlocks.Add(bs);
                    break;
            }
        });
        MergeEulerRotationDefault(eulerStmts);
        CollapseCrossTypeCoroutineFactories(coroutineDecls);
        RestoreDeadVectorDistance(distBlocks);

        NativeEscapeSanitizer.Apply(tree, in flags);
        IteratorFixups.DropUnrecoveredArrayInitializers(tree);
        PurgeDiscardsAndDeadStatements(tree);
        FixLeakedAndConstantPatterns(tree);
        FoldDoubleUnaryMinus(tree);

        var emptyTypeArgs = new List<SimpleType>();
        var boxedCtorCasts = new List<CastExpression>();
        var delegOces = new List<ObjectCreateExpression>();
        var refDirs = new List<DirectionExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st when st.Identifier.Length == 0 && st.Role == Roles.TypeArgument:
                    emptyTypeArgs.Add(st);
                    break;
                case CastExpression { Expression: CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: ObjectCreateExpression } } cast:
                    boxedCtorCasts.Add(cast);
                    break;
                case ObjectCreateExpression { Arguments.Count: 2 } oce:
                    delegOces.Add(oce);
                    break;
                case DirectionExpression dir when dir.Parent is ParenthesizedExpression or CastExpression or BinaryOperatorExpression or UnaryOperatorExpression:
                    refDirs.Add(dir);
                    break;
            }
        });

        foreach (var st in emptyTypeArgs)
            if (st.Parent is not null)
                st.ReplaceWith(ReplacementForTypeArgument(st));

        foreach (var cast in boxedCtorCasts)
            if (cast.Parent is not null && cast.Expression is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: ObjectCreateExpression oce }
                && SameGenericDefinition(cast.Type, oce.Type) && oce.Arguments.Count == 1)
                cast.ReplaceWith(new ObjectCreateExpression(cast.Type.Clone(), oce.Arguments.Single().Detach()));

        // new D(target, (IntPtr)0) / new D(target, default(nint)): the delegate's target method could not be recovered. Keep it compilable and explicit.
        foreach (var oce in delegOces)
            if (oce.Parent is not null && oce.Arguments.Count == 2 && IsUnresolvedDelegatePtr(oce.Arguments.First(), oce.Arguments.Last()))
                oce.ReplaceWith(new InvocationExpression(
                    new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                        "Reinterpret", oce.Type.Clone()),
                    new PrimitiveExpression("unresolved delegate target")));

        foreach (var dir in refDirs)
            if (dir.Parent is ParenthesizedExpression or CastExpression or BinaryOperatorExpression or UnaryOperatorExpression)
                dir.ReplaceWith(dir.Expression.Detach());

        CompilePatterns.Apply(tree, in flags, visibleInReference);
        CastFixups.StripObjectDelegateCasts(tree);
        CastFixups.StripObjectAssignmentCasts(tree);
        CastFixups.RetargetOpaqueCasts(tree);
        ReinterpretFixups.Apply(tree);
        RetargetValuePointerCasts(tree);
        CastFixups.RetargetInvalidValueCasts(tree);
        CastFixups.InsertObjectCastsFromTypeParameters(tree);
        DisambiguateMathRound(tree);
        DropHiddenStateMachineCalls(tree);
        CastFixups.WrapNullPatternOperands(tree);
        IteratorFixups.UnaddressIteratorAddressOf(tree);
        IteratorFixups.StripThisStoreStatements(tree);
        UnwrapRefArgumentsToValueParameters(tree, compilation);
        MaterializeRefArguments(tree);
        UnwrapReinterpretBool(tree);
        ReinterpretFixups.FoldEnums(tree);
        ReinterpretFixups.FoldZeroes(tree);
        StripRedundantZeroFieldStores(tree);
        HoistRefAssignTargetLocals(tree);
        StripImmutableKeyValuePairFieldStores(tree);
        FoldReinterpretFloatLocals(tree);
        FixDoubleToFloatAndThisAddress(tree, in flags);
        FixLeakedTypeParameters(tree);
        PurgeDiscardsAndDeadStatements(tree);
        EmptyIfRemover.Apply(tree);
        CompileHygiene.RefreshUnsafe(tree);
    }

    private static void RewriteMemberCalls(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            var rawMemberName = (call.Target as MemberReferenceExpression)?.MemberName
                ?? (call.Target as PointerReferenceExpression)?.MemberName;
            if (rawMemberName is not null && rawMemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
            {
                if (call.Parent is ExpressionStatement es) es.Remove();
                else if (rawMemberName.EndsWith("Equals", StringComparison.Ordinal)) call.ReplaceWith(new PrimitiveExpression(false));
                else call.ReplaceWith(new PrimitiveExpression(0));
                continue;
            }
            if (call.Target is not MemberReferenceExpression target) continue;
            var args = call.Arguments.ToList();
            if (target.MemberName == "get_Item" && args.Count >= 1 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
            {
                Expression rep = new IndexerExpression(target.Target.Detach(), args.Select(a => a.Detach()));
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName == "set_Item" && args.Count >= 2 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
                call.ReplaceWith(new AssignmentExpression(new IndexerExpression(target.Target.Detach(), args.Take(args.Count - 1).Select(a => a.Detach())), args[^1].Detach()));
            else if (target.MemberName.StartsWith("get_", StringComparison.Ordinal) && args.Count == 0 && IsAccessor(call))
            {
                Expression rep = new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]);
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName.StartsWith("set_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), args[0].Detach()));
            else if (target.MemberName.StartsWith("add_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), AssignmentOperatorType.Add, args[0].Detach()));
            else if (target.MemberName.StartsWith("remove_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[7..]), AssignmentOperatorType.Subtract, args[0].Detach()));
            else if (target.MemberName is ".ctor" or "_ctor" && call.Parent is ExpressionStatement s)
                RewriteCtorStatement(call, target, args, s);
            else if (target.MemberName is ".cctor" or "_cctor" && call.Parent is ExpressionStatement sCctor)
                sCctor.Remove();
            else if (target.MemberName == "CreateString")
                call.ReplaceWith(new ObjectCreateExpression(new PrimitiveType("string"), args.Select(a => a.Detach())));
            else if (target.MemberName == "GetTextContainerLocalCorners" && args.Count == 0 && call.Parent is ExpressionStatement)
                target.MemberName = "ForceMeshUpdate";
            else if (target.MemberName == "ComputeStringHash" && args.Count == 1)
                call.ReplaceWith(new CastExpression(new PrimitiveType("uint"), new InvocationExpression(new MemberReferenceExpression(args[0].Detach(), "GetHashCode"))));
            else if (target.MemberName == "AsPointer" && args.Count == 1 && IsUnsafeTarget(target.Target))
            {
                var raw = args[0] is DirectionExpression d ? d.Expression.Detach() : args[0].Detach();
                AstNode anchor = call;
                while (anchor.Parent is ParenthesizedExpression paren) anchor = paren;
                while (anchor.Parent is CastExpression midCast && IsNintAstType(midCast.Type))
                {
                    AstNode next = midCast;
                    while (next.Parent is ParenthesizedExpression mp) next = mp;
                    if (next.Parent is CastExpression outer && outer.Type is not ComposedType { PointerRank: > 0 })
                        anchor = next;
                    else
                        break;
                }
                if (anchor.Parent is CastExpression outerCast && outerCast.Type is not ComposedType { PointerRank: > 0 })
                {
                    var reinterpType = outerCast.Type.Clone();
                    outerCast.ReplaceWith(new InvocationExpression(
                        new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                            "Reinterpret", reinterpType),
                        raw));
                }
                else
                {
                    call.ReplaceWith(new InvocationExpression(
                        new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                            "Reinterpret", new SimpleType("nint")),
                        raw));
                }
            }
            else if (target.MemberName == "As" && target.TypeArguments.Count == 2 && args.Count == 1
                && IsUnsafeTarget(target.Target)
                && args[0] is DirectionExpression { Expression: var asInner }
                && UnwrapParens(asInner) is not (IdentifierExpression or MemberReferenceExpression or IndexerExpression or PointerReferenceExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference }))
            {
                call.ReplaceWith(new InvocationExpression(
                    new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                        "Reinterpret", target.TypeArguments.Last().Clone()),
                    asInner.Detach()));
            }
            else if (target.MemberName == "Reinterpret" && args.Count == 1 && target.TypeArguments.Count == 1)
            {
                var tArg = target.TypeArguments.First();
                if (tArg is ComposedType { PointerRank: > 0 } ptrT)
                {
                    call.ReplaceWith(new CastExpression(ptrT.Clone(), new InvocationExpression(
                        new MemberReferenceExpression(target.Target.Detach(), "Reinterpret", new SimpleType("nint")),
                        args[0].Detach())));
                }
                else if (IsSingleAstType(tArg) && TryEvalConstInt(args[0], out var floatBits))
                {
                    var f = BitConverter.Int32BitsToSingle(unchecked((int)floatBits));
                    if (!float.IsNaN(f) && !float.IsInfinity(f))
                        call.ReplaceWith(new PrimitiveExpression(f));
                }
                else if (IsDoubleAstType(tArg) && TryEvalConstInt(args[0], out var doubleBits))
                {
                    var d = BitConverter.Int64BitsToDouble(doubleBits);
                    if (!double.IsNaN(d) && !double.IsInfinity(d))
                        call.ReplaceWith(new PrimitiveExpression(d));
                }
            }
            else if (target.MemberName == "Write" && args.Count == 2 && IsUnsafeTarget(target.Target))
            {
                if (args[0] is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var lhs })
                {
                    if (args[1] is NullReferenceExpression && call.Parent is ExpressionStatement s0) s0.Remove();
                    else call.ReplaceWith(new AssignmentExpression(lhs.Detach(), args[1].Detach()));
                }
                else if (call.Parent is ExpressionStatement s1)
                {
                    if (args[1] is InvocationExpression or ObjectCreateExpression) s1.Expression = args[1].Detach();
                    else s1.Remove();
                }
                else call.ReplaceWith(args[1].Detach());
            }
            else if (target.MemberName == "CallNative" && args.Any(a => a is NamedArgumentExpression))
            {
                var ordered = args.Select((a, idx) => (a, key: CallNativeOrder(a, idx))).OrderBy(x => x.key)
                    .Select(x => x.a is NamedArgumentExpression na ? na.Expression.Detach() : x.a.Detach()).ToList();
                call.Arguments.Clear();
                foreach (var a in ordered) call.Arguments.Add(a);
            }
        }
    }

    private static void MergeEulerRotationDefault(List<ExpressionStatement> candidates)
    {
        foreach (var es in candidates)
        {
            if (es.Parent is null || es.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Euler", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } } euler)
                continue;
            if (es.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "rotation" } rotLhs, Right: DefaultValueExpression } } nextRot)
            {
                nextRot.Expression = new AssignmentExpression(rotLhs.Detach(), euler.Detach());
                es.Remove();
            }
        }
    }

    private static int CallNativeOrder(Expression a, int idx) => a is NamedArgumentExpression na
        ? na.Name switch { "native" => 0, "arg1" => 1, "arg2" => 2, "arg3" => 3, "arg4" => 4, _ => 10 + idx }
        : idx;

    private static void CollapseCrossTypeCoroutineFactories(List<VariableDeclarationStatement> candidates)
    {
        foreach (var decl in candidates)
        {
            if (decl.Parent is not BlockStatement block) continue;
            var v = decl.Variables.Single();
            if (v.Initializer is not ObjectCreateExpression { Type: MemberType mt } || ParseStateMachineFactory(mt.MemberName) is not { } factoryName) continue;
            var stmts = block.Statements.ToList();
            var idx = stmts.IndexOf(decl) + 1;
            var setup = new List<Statement>();
            Expression? receiver = null;
            var bad = false;
            while (idx < stmts.Count && stmts[idx] is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                && id.Identifier == v.Name)
            {
                if (m.MemberName is "<>1__state" or "__1__state") { }
                else if (m.MemberName is "<>4__this" or "__4__this") receiver = a.Right;
                else { bad = true; break; }
                setup.Add(stmts[idx++]);
            }
            if (bad || receiver is null) continue;
            var uses = new List<IdentifierExpression>();
            AstWalk.Collect<IdentifierExpression>(block, i =>
            {
                if (i.Identifier != v.Name) return false;
                for (AstNode? a = i.Parent; a is not null && a != block; a = a.Parent)
                    if (a == decl || setup.Contains(a)) return false;
                return true;
            }, uses);
            if (uses.Count != 1) continue;
            uses[0].ReplaceWith(new InvocationExpression(new MemberReferenceExpression(receiver.Clone(), factoryName)));
            foreach (var s in setup) s.Remove();
            decl.Remove();
        }
    }

    private static string? ParseStateMachineFactory(string memberName)
    {
        if (memberName.StartsWith('<') && memberName.IndexOf(">d__", StringComparison.Ordinal) is > 1 and var idx1)
            return memberName[1..idx1];
        if (memberName.StartsWith('_') && memberName.IndexOf("_d__", StringComparison.Ordinal) is > 1 and var idx2)
            return memberName[1..idx2];
        return null;
    }

    private static void RewriteCtorStatement(InvocationExpression call, MemberReferenceExpression target, List<Expression> args, ExpressionStatement s)
    {
        if (s.GetParent<ConstructorDeclaration>() is not null && args.Count == 0 && Unwrap(target.Target) is BaseReferenceExpression or ThisReferenceExpression)
        { s.Remove(); return; }
        if (target.Target is IdentifierExpression local && s.PrevSibling is VariableDeclarationStatement { Variables.Count: 1 } d
            && d.Variables.Single().Name == local.Identifier && d.Variables.Single().Initializer is ObjectCreateExpression { Arguments.Count: 0 } oce0)
        {
            if (call.Annotation<InvocationResolveResult>()?.Member is IMethod ctorM
                && oce0.Annotation<ResolveResult>()?.Type.GetDefinition() is { } createdTd
                && ctorM.DeclaringTypeDefinition is { } ctorTd
                && !Equals(ctorTd, createdTd))
            {
                s.Remove();
                return;
            }
            foreach (var a in args) oce0.Arguments.Add(a.Detach());
            s.Remove();
            return;
        }
        if (target.Target is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterp } outer
            && reinterp.TypeArguments.Count == 1
            && outer.Arguments.FirstOrDefault() is IdentifierExpression or MemberReferenceExpression)
        {
            var ctorType = reinterp.TypeArguments.First();
            var loc = outer.Arguments.First();
            if (args.Count == 0 && ctorType is PrimitiveType { Keyword: "object" })
            {
                // System.Object's base constructor on existing storage does not create or assign a new object.
                s.Remove();
                return;
            }
            var isDelegate = args.Count == 2 && (ctorType.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
                || !ReferenceEquals(UnwrapLdftn(args[1]), args[1]));
            Expression? rhs = null;
            if (isDelegate)
            {
                var fn = UnwrapLdftn(args[1]);
                if (fn is IdentifierExpression or MemberReferenceExpression)
                {
                    var recv = args[0];
                    while (true)
                    {
                        while (recv is ParenthesizedExpression pe) recv = pe.Expression;
                        if (recv is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast) { recv = objCast.Expression; continue; }
                        if (recv is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr, Arguments.Count: 1 }
                            && mr.TypeArguments.FirstOrDefault() is PrimitiveType { Keyword: "object" })
                        {
                            recv = mr.Parent is InvocationExpression inv ? inv.Arguments.First() : recv;
                            continue;
                        }
                        break;
                    }
                    if (recv is not NullReferenceExpression and not DefaultValueExpression and not PrimitiveExpression { Value: 0 or 0L }
                        && recv.Annotation<ResolveResult>()?.Type is { IsReferenceType: false })
                    {
                        rhs = new InvocationExpression(
                            new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                                "Reinterpret", ctorType.Clone()),
                            new DefaultValueExpression(new SimpleType("nint")));
                    }
                    else
                    {
                        var delArg = recv is NullReferenceExpression or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }
                            ? fn.Clone()
                            : fn is IdentifierExpression fid ? new MemberReferenceExpression(recv.Detach(), fid.Identifier)
                            : fn is MemberReferenceExpression fmr && fmr.Target is TypeReferenceExpression ? new MemberReferenceExpression(recv.Detach(), fmr.MemberName)
                            : fn.Clone();
                        rhs = new ObjectCreateExpression(ctorType.Clone(), delArg);
                    }
                }
            }
            else if (ctorType.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsAbstract == true
                || (s.GetParent<SyntaxTree>() is { } stTree && IsAbstractTypeInTree(stTree, ctorType)))
            {
                rhs = new InvocationExpression(
                    new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                        "Reinterpret", ctorType.Clone()),
                    new ObjectCreateExpression(new PrimitiveType("object")));
            }
            else
            {
                var oce = new ObjectCreateExpression(ctorType.Clone());
                foreach (var a in args) oce.Arguments.Add(a.Detach());
                rhs = oce;
            }
            if (rhs is not null)
            {
                var locType = loc.Annotation<ResolveResult>()?.Type;
                var ctorResolved = ctorType.Annotation<TypeResolveResult>()?.Type;
                var needsReinterp = locType is not null
                    && !locType.IsKnownType(KnownTypeCode.Object)
                    && locType.Kind != TypeKind.Unknown
                    && !(isDelegate && locType.Kind == TypeKind.Delegate)
                    && !(ctorResolved is not null && locType.Equals(ctorResolved));
                if (needsReinterp)
                {
                    var astBuilder = new TypeSystemAstBuilder();
                    rhs = new InvocationExpression(
                        new MemberReferenceExpression(new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                            "Reinterpret", astBuilder.ConvertType(locType!)),
                        rhs);
                }
                s.Expression = new AssignmentExpression(loc.Detach(), rhs);
                return;
            }
        }
        s.Remove();
    }

    /// <summary>
    /// ILSpy labels an argument with the parameter name the call was resolved against, but the emitted declarations come
    /// from the lifted stub, which can name that parameter differently (<c>SetVisible(value: true)</c> against
    /// <c>SetVisible(bool isVisible)</c> — CS1739). When no declaration of that name and arity anywhere in the tree has
    /// the label at that position, the label is the stale one and the positional form is what binds.
    ///
    /// Only <c>value</c> is dropped by default: it is the name a property setter's parameter carries, so a label with
    /// that name on a method call can never be the callee's real parameter — the lifter produced it by resolving the
    /// call through a setter. Other mismatched labels stay, because dropping them was measured to regress assembly
    /// builds where the label carried the argument's real position.
    ///
    /// A call to a method of the containing type is emitted with a bare identifier (<c>SetConsumeActive(value: false)</c>)
    /// or through <c>base</c>, not as a member reference, so those targets are matched by their simple name too.
    /// </summary>
    internal static void DropUnmatchedArgumentLabels(SyntaxTree tree, string? restrictToLabel = "value")
    {
        var declarations = new Dictionary<(string Name, int Arity), List<AstNodeCollection<ParameterDeclaration>>>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is not MethodDeclaration method) return;
            var key = (method.Name, method.Parameters.Count);
            if (!declarations.TryGetValue(key, out var list)) declarations[key] = list = new();
            list.Add(method.Parameters);
        });
        if (declarations.Count == 0) return;

        foreach (var invocation in AstWalk.Collect<InvocationExpression>(tree))
        {
            var callee = invocation.Target switch
            {
                MemberReferenceExpression member => member.MemberName,
                IdentifierExpression identifier => identifier.Identifier,
                BaseReferenceExpression => (invocation.Target.Parent as MemberReferenceExpression)?.MemberName,
                _ => null,
            };
            if (callee is null) continue;
            if (!invocation.Arguments.Any(a => a is NamedArgumentExpression)) continue;
            if (!declarations.TryGetValue((callee, invocation.Arguments.Count), out var candidates))
            {
                // The callee is declared in another type of this assembly (`base.X(…)`, whose tree is printed
                // separately), so its parameters cannot be checked here. A one-argument call cannot have a
                // named/positional ordering problem, so the sentinel label can still go.
                if (invocation.Arguments.Count == 1 && restrictToLabel is not null
                    && invocation.Arguments.Single() is NamedArgumentExpression { Name: var loneName } lone
                    && loneName == restrictToLabel)
                {
                    lone.ReplaceWith(lone.Expression.Detach());
                }
                continue;
            }
            // A list with a single label has no ordering to disturb: the call site's arguments are in declaration
            // order, so the positional form binds the same thing. Any label that the declaration does not carry at
            // its own position is then a stale one. With several labels, only the sentinel is dropped.
            var labelsLeft = invocation.Arguments.OfType<NamedArgumentExpression>().Count();
            var index = 0;
            var namedBefore = false;
            foreach (var argument in invocation.Arguments.ToList())
            {
                var position = index++;
                if (argument is not NamedArgumentExpression named) continue;
                labelsLeft--;   // labels after this one are still named: `namedAfter`
                var onlyLabel = labelsLeft == 0 && !namedBefore;
                var isSentinel = onlyLabel || restrictToLabel is null || named.Name == restrictToLabel;
                // Dropping the label makes the argument positional. A named argument in front of it would then
                // precede a positional one (CS8323); a named argument behind it names a parameter by name, and the
                // newly positional argument may land on that very parameter (CS1744: `AssignLocal(value: a, symref: b)`
                // became `AssignLocal(a, symref: b)`). Both are left untouched, so only the last label can go.
                if (isSentinel && labelsLeft == 0 && !namedBefore
                    && !candidates.Any(p => position < p.Count && p.ElementAt(position).Name == named.Name))
                {
                    named.ReplaceWith(named.Expression.Detach());
                    continue;
                }
                namedBefore = true;
            }
        }
    }

    private static void RestoreDeadVectorDistance(List<BlockStatement> blocks)
    {
        foreach (var block in blocks)
        {
            for (Statement? s = block.Statements.FirstOrDefault(); s is not null && s.NextSibling is Statement next;)
            {
                var nextNext = next.NextSibling as Statement;
                if (s is ExpressionStatement s1 && next is ExpressionStatement s2
                    && UnwrapDiscard(s1.Expression) is MemberReferenceExpression { MemberName: "position" } e1
                    && UnwrapDiscard(s2.Expression) is MemberReferenceExpression { MemberName: "position" } e2
                    && e1.ToString() != e2.ToString())
                {
                    var v3Dist = new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Vector3")), "Distance"), e1.Detach(), e2.Detach());
                    var distField = FindUnusedDistanceField(block);
                    if (distField is not null)
                    {
                        var varName = PickFreeName(block, "num");
                        var decl = new VariableDeclarationStatement(new PrimitiveType("float"), varName, v3Dist);
                        s1.ReplaceWith(decl);
                        var emptyIf = new IfElseStatement(new BinaryOperatorExpression(new IdentifierExpression(varName), BinaryOperatorType.LessThan, new IdentifierExpression(distField)), new BlockStatement());
                        s2.ReplaceWith(emptyIf);
                    }
                    else
                    {
                        s1.Expression = v3Dist;
                        s2.Remove();
                    }
                    s = nextNext;
                    continue;
                }
                s = next;
            }
        }
    }

    private static string? FindUnusedDistanceField(BlockStatement block)
    {
        var method = block.GetParent<MethodDeclaration>();
        var type = method?.GetParent<TypeDeclaration>();
        if (method is null || type is null) return null;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(method, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
            else if (n is MemberReferenceExpression mr) used.Add(mr.MemberName);
        });
        return type.Members.OfType<FieldDeclaration>()
            .Where(f => f.ReturnType is PrimitiveType { Keyword: "float" })
            .SelectMany(f => f.Variables)
            .Select(v => v.Name)
            .FirstOrDefault(n => n.EndsWith("Distance", StringComparison.OrdinalIgnoreCase) && !used.Contains(n));
    }

    private static string PickFreeName(BlockStatement block, string baseName)
    {
        var method = block.GetParent<MethodDeclaration>();
        var taken = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<VariableInitializer>(method ?? (AstNode)block, v => taken.Add(v.Name));
        if (method is not null)
            foreach (var p in method.Parameters) taken.Add(p.Name);
        if (!taken.Contains(baseName)) return baseName;
        for (var n = 1; ; n++) { var c = $"distance{(n == 1 ? "" : n.ToString())}"; if (!taken.Contains(c)) return c; }
    }

    private static void PurgeDiscardsAndDeadStatements(SyntaxTree tree)
    {
        foreach (var s in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (s.Parent is null) continue;
            if (s.Expression is InvocationExpression { Arguments.Count: 0, Target: IdentifierExpression { Identifier: "Finalize" } or MemberReferenceExpression { MemberName: "Finalize" } })
            { s.Remove(); continue; }
            if (s.Expression is InvocationExpression { Target: PointerReferenceExpression ptrTarget } && ptrTarget.MemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
            { s.Remove(); continue; }
            if (IsDelegateCreation(Unwrap(s.Expression)))
            { s.Remove(); continue; }
            if (s.Expression is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } } da)
            {
                var rhs = Unwrap(da.Right);
                if (rhs is InvocationExpression { Target: PointerReferenceExpression pt } && pt.MemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
                    s.Remove();
                else if (!IsReinterpretCall(rhs) && rhs is InvocationExpression or ObjectCreateExpression && !IsDelegateCreation(rhs))
                    s.Expression = rhs.Detach();
                else s.Remove();
                continue;
            }
            if (s.Expression is AssignmentExpression daRval && HasRvalueRoot(daRval.Left))
            {
                var rhs = Unwrap(daRval.Right);
                if (!IsReinterpretCall(rhs) && rhs is InvocationExpression or ObjectCreateExpression && !IsDelegateCreation(rhs))
                    s.Expression = rhs.Detach();
                else
                    s.Remove();
                continue;
            }

            var expr = UnwrapParens(s.Expression);
            if (!IsReinterpretCall(expr) && expr is not (BinaryOperatorExpression or UnaryOperatorExpression { Operator: not (UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement or UnaryOperatorType.Await) }
                or MemberReferenceExpression or IdentifierExpression or PrimitiveExpression or NullReferenceExpression
                or DefaultValueExpression or ConditionalExpression or CastExpression or AsExpression or IsExpression
                or TypeReferenceExpression or IndexerExpression)) continue;

            var sideEffects = new List<Expression>();
            if (!IsReinterpretCall(expr) && expr is InvocationExpression or ObjectCreateExpression or AssignmentExpression)
                sideEffects.Add(expr);
            AstWalk.Collect<Expression>(expr, e => !IsReinterpretCall(e) && e is InvocationExpression or ObjectCreateExpression or AssignmentExpression, sideEffects);
            if (sideEffects.Count == 0) { s.Remove(); continue; }
            var se0 = sideEffects[0];
            var hasEnclosingSideEffect = false;
            if (s.Parent is BlockStatement && sideEffects.Count == 1)
            {
                for (AstNode? a = se0.Parent; a is not null && a != expr; a = a.Parent)
                {
                    if (a is Expression ae && !IsReinterpretCall(ae) && ae is InvocationExpression or ObjectCreateExpression or AssignmentExpression)
                    {
                        hasEnclosingSideEffect = true;
                        break;
                    }
                }
            }
            if (s.Parent is BlockStatement && sideEffects.Count == 1 && !hasEnclosingSideEffect && !IsDelegateCreation(se0))
                s.Expression = se0.Detach();
            else s.Remove();
        }
    }

    private static bool HasRvalueRoot(Expression e)
    {
        while (true)
        {
            e = Unwrap(e);
            if (e is DefaultValueExpression or NullReferenceExpression) return true;
            if (e is MemberReferenceExpression mre) { e = mre.Target; continue; }
            if (e is IndexerExpression ie) { e = ie.Target; continue; }
            return false;
        }
    }

    private static void FixLeakedTypeParameters(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        AstWalk.Collect<SimpleType>(tree, static st =>
            st.Identifier.Length > 0 && !(st.Role == Roles.TypeArgument && st.Identifier.Length == 0)
            && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T"),
            leaked);
        FixLeakedTypeParametersCore(leaked);
    }

    private static void FixLeakedTypeParametersCore(List<SimpleType> leaked)
    {
        foreach (var st in leaked)
        {
            if (st.Parent is null) continue;
            var rt = st.Annotation<TypeResolveResult>()?.Type;
            if (rt is not null && rt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)) continue;
            var isDeclared = false;
            for (AstNode? a = st.Parent; a is not null && !isDeclared; a = a.Parent)
            {
                switch (a)
                {
                    case TypeDeclaration td:
                        foreach (var tp in td.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case MethodDeclaration md:
                        foreach (var tp in md.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case DelegateDeclaration dd:
                        foreach (var tp in dd.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                }
            }
            if (!isDeclared)
                st.ReplaceWith(st.Role == Roles.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void FixLeakedAndConstantPatterns(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        var arrays = new List<ArrayCreateExpression>();
        var casts = new List<CastExpression>();
        var bins = new List<BinaryOperatorExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st when st.Parent is not null && st.Identifier.Length > 0
                    && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T"):
                    leaked.Add(st);
                    break;
                case ArrayCreateExpression ace when ace.Arguments.Count > 0:
                    arrays.Add(ace);
                    break;
                case CastExpression c when c.Type is PrimitiveType { Keyword: "uint" or "ulong" or "byte" or "ushort" or "int" or "sbyte" or "short" }:
                    casts.Add(c);
                    break;
                case BinaryOperatorExpression b when b.Parent is not (BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression):
                    bins.Add(b);
                    break;
            }
        });

        FixLeakedTypeParametersCore(leaked);

        foreach (var ace in arrays)
        {
            foreach (var arg in ace.Arguments.ToList())
            {
                if (!HasIdentMemberOrCall(arg) && TryEvalConstInt(arg, out var len) && len < 0)
                    arg.ReplaceWith(new PrimitiveExpression(0));
            }
        }

        for (var i = casts.Count - 1; i >= 0; i--)
        {
            var cast = casts[i];
            if (cast.Parent is null or UncheckedExpression || HasUncheckedAncestor(cast)) continue;
            if (HasIdentMemberOrCall(cast.Expression)) continue;
            var kw = ((PrimitiveType)cast.Type).Keyword;
            if (!AstWalk.HasAny<DefaultValueExpression>(cast.Expression))
            {
                if (TryEvalConstInt(cast.Expression, out var intVal))
                {
                    if (IsIntInTargetRange(kw, intVal)) continue;
                }
                else if (TryEvalConstFloat(cast.Expression, out var dblVal)
                    && double.IsFinite(dblVal)
                    && TryConvertFloatInRange(kw, dblVal, out var folded))
                {
                    if (Unwrap(cast.Expression) is BinaryOperatorExpression or UnaryOperatorExpression)
                        cast.ReplaceWith(new PrimitiveExpression(folded));
                    continue;
                }
            }
            if (HasPrimOrDefault(cast.Expression))
                cast.ReplaceWith(new UncheckedExpression(cast.Clone()));
        }

        for (var i = bins.Count - 1; i >= 0; i--)
        {
            var bin = bins[i];
            if (bin.Parent is null or BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression) continue;
            if (!HasIdentMemberOrCall(bin) && TryEvalDefaultComparison(bin, out var constBool))
            {
                bin.ReplaceWith(new PrimitiveExpression(constBool));
                continue;
            }
            if (HasUncheckedAncestor(bin)) continue;
            if (!AstWalk.HasAny<DefaultValueExpression>(bin)) continue;
            if (HasIdentMemberOrCall(bin)) continue;
            bin.ReplaceWith(new UncheckedExpression(bin.Clone()));
        }

        foreach (var ifs in AstWalk.Collect<IfElseStatement>(tree, static s => s.Condition is PrimitiveExpression { Value: bool } && s.Parent is BlockStatement))
        {
            if (ifs.Parent is not BlockStatement block || ifs.Condition is not PrimitiveExpression { Value: bool condVal }) continue;
            if (!condVal)
            {
                if (ifs.FalseStatement.IsNull)
                    ifs.Remove();
                else if (ifs.FalseStatement is BlockStatement fb && !fb.Statements.OfType<VariableDeclarationStatement>().Any())
                {
                    foreach (var st in fb.Statements.ToList())
                        block.InsertChildBefore(ifs, st.Detach(), BlockStatement.StatementRole);
                    ifs.Remove();
                }
                else
                {
                    var rep = ifs.FalseStatement.Detach();
                    if (rep is BlockStatement || !rep.Descendants.OfType<VariableDeclarationStatement>().Any())
                        ifs.ReplaceWith(rep);
                }
            }
            else if (ifs.TrueStatement is BlockStatement tb && !tb.Statements.OfType<VariableDeclarationStatement>().Any())
            {
                foreach (var st in tb.Statements.ToList())
                    block.InsertChildBefore(ifs, st.Detach(), BlockStatement.StatementRole);
                ifs.Remove();
            }
        }

        static bool TryEvalDefaultComparison(BinaryOperatorExpression b, out bool result)
        {
            result = false;
            if (b.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual))
                return false;
            if (!TryZeroConst(b.Left, out var lIsDef, out var lv) || !TryZeroConst(b.Right, out var rIsDef, out var rv))
                return false;
            if (!lIsDef && !rIsDef) return false;
            result = b.Operator switch
            {
                BinaryOperatorType.Equality => lv == rv,
                BinaryOperatorType.InEquality => lv != rv,
                BinaryOperatorType.LessThan => lv < rv,
                BinaryOperatorType.LessThanOrEqual => lv <= rv,
                BinaryOperatorType.GreaterThan => lv > rv,
                BinaryOperatorType.GreaterThanOrEqual => lv >= rv,
                _ => false,
            };
            return true;
        }

        static bool TryZeroConst(Expression e, out bool isDefault, out long val)
        {
            e = UnwrapParens(e);
            if (e is DefaultValueExpression dve && dve.Type is PrimitiveType
                {
                    Keyword: "int" or "uint" or "long" or "ulong" or "byte" or "sbyte" or "short" or "ushort" or "bool" or "char"
                })
            {
                isDefault = true;
                val = 0;
                return true;
            }
            isDefault = false;
            return TryEvalConstInt(e, out val);
        }

        static bool HasUncheckedAncestor(AstNode n)
        {
            for (AstNode? a = n.Parent; a is not null; a = a.Parent)
                if (a is UncheckedExpression) return true;
            return false;
        }
        static bool HasIdentMemberOrCall(AstNode n) =>
            n is IdentifierExpression or MemberReferenceExpression or InvocationExpression
            || AstWalk.HasAny(n, static x => x is IdentifierExpression or MemberReferenceExpression or InvocationExpression);
        static bool HasPrimOrDefault(AstNode n) =>
            n is PrimitiveExpression or DefaultValueExpression
            || AstWalk.HasAny(n, static x => x is PrimitiveExpression or DefaultValueExpression);
    }

    private static bool IsStrictDerivedType(IType derived, IType baseType) =>
        !derived.Equals(baseType) && derived.GetAllBaseTypes().Any(b => b.Equals(baseType));

    private static bool IsNonNullableValueTarget(Expression target)
    {
        var vt = target.Annotation<ResolveResult>()?.Type;
        if (vt is not null && vt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter))
            return vt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(vt, "Value");
        if (target is DefaultValueExpression dve && dve.Type is not ComposedType { HasNullableSpecifier: true }
            && dve.Type is not SimpleType { Identifier: "Nullable" } && dve.Type is not MemberType { MemberName: "Nullable" })
        {
            var dt = dve.Type.Annotation<TypeResolveResult>()?.Type;
            return dt is not null && dt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                && dt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(dt, "Value");
        }
        return false;
    }

    private static PrimitiveType ReplacementForTypeArgument(SimpleType st)
    {
        ITypeDefinition? def = null;
        int argIndex = -1;
        if (st.Parent is SimpleType pst)
        {
            argIndex = pst.TypeArguments.TakeWhile(a => a != st).Count();
            def = pst.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberType pmt)
        {
            argIndex = pmt.TypeArguments.TakeWhile(a => a != st).Count();
            def = pmt.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberReferenceExpression pmr)
        {
            argIndex = pmr.TypeArguments.TakeWhile(a => a != st).Count();
            if ((pmr.Parent as InvocationExpression)?.Annotation<InvocationResolveResult>()?.Member is IMethod pm
                && argIndex >= 0 && argIndex < pm.TypeParameters.Count && pm.TypeParameters[argIndex].HasValueTypeConstraint)
                return new PrimitiveType("int");
        }
        if (def is not null && argIndex >= 0 && argIndex < def.TypeParameters.Count && def.TypeParameters[argIndex].HasValueTypeConstraint)
            return new PrimitiveType("int");
        return new PrimitiveType("object");
    }

    private static bool IsDelegateCreation(Expression e) => e is ObjectCreateExpression oce && (
        oce.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Delegate
        || oce.Type.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
        || (oce.Arguments.Count == 1 && (oce.Arguments.Single() is AnonymousMethodExpression or LambdaExpression
            || oce.Arguments.Single().Annotation<ResolveResult>()?.GetType().Name == "MethodGroupResolveResult")));

    private static bool IsAbstractTypeInTree(SyntaxTree tree, AstType type)
    {
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        if (string.IsNullOrEmpty(name)) return false;
        var found = false;
        AstWalk.Visit<TypeDeclaration>(tree, td =>
        {
            if (!found && td.Modifiers.HasFlag(Modifiers.Abstract) && td.Name == name) found = true;
        });
        return found;
    }

    private static bool IsTypeNameInSet(HashSet<string> names, AstType type)
    {
        if (names.Count == 0) return false;
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        return !string.IsNullOrEmpty(name) && names.Contains(name);
    }

    private static bool TryEvalConstInt(Expression expr, out long value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstInt(p.Expression, out value);
            case DefaultValueExpression:
                return true;
            case PrimitiveExpression { Value: byte or sbyte or short or ushort or int or uint or long } pe:
                value = Convert.ToInt64(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstInt(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = unchecked(-uv); return true; }
                if (u.Operator == UnaryOperatorType.BitNot) { value = ~uv; return true; }
                return false;
            case CastExpression c when TryEvalConstInt(c.Expression, out var cv) && c.Type is PrimitiveType pt:
                switch (pt.Keyword)
                {
                    case "int": value = unchecked((int)cv); return true;
                    case "uint": value = unchecked((uint)cv); return true;
                    case "long": value = cv; return true;
                    case "short": value = unchecked((short)cv); return true;
                    case "ushort": value = unchecked((ushort)cv); return true;
                    case "sbyte": value = unchecked((sbyte)cv); return true;
                    case "byte": value = unchecked((byte)cv); return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstInt(b.Left, out var lv) && TryEvalConstInt(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = unchecked(lv + rv); return true;
                    case BinaryOperatorType.Subtract: value = unchecked(lv - rv); return true;
                    case BinaryOperatorType.Multiply: value = unchecked(lv * rv); return true;
                    case BinaryOperatorType.ShiftLeft: value = unchecked(lv << (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.ShiftRight: value = unchecked(lv >> (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.UnsignedShiftRight: value = unchecked((long)((ulong)lv >>> (int)(rv & 0x3F))); return true;
                    case BinaryOperatorType.BitwiseAnd: value = lv & rv; return true;
                    case BinaryOperatorType.BitwiseOr: value = lv | rv; return true;
                    case BinaryOperatorType.ExclusiveOr: value = lv ^ rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = unchecked(lv / rv); return true;
                    case BinaryOperatorType.Modulus when rv != 0: value = unchecked(lv % rv); return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static bool IsIntInTargetRange(string keyword, long value) => keyword switch
    {
        "sbyte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
        "byte" => value is >= byte.MinValue and <= byte.MaxValue,
        "short" => value is >= short.MinValue and <= short.MaxValue,
        "ushort" => value is >= ushort.MinValue and <= ushort.MaxValue,
        "int" => value is >= int.MinValue and <= int.MaxValue,
        "uint" => value is >= uint.MinValue and <= uint.MaxValue,
        "long" => true,
        "ulong" => value >= 0,
        _ => false,
    };

    private static bool TryConvertFloatInRange(string keyword, double value, out object converted)
    {
        converted = 0;
        var t = Math.Truncate(value);
        switch (keyword)
        {
            case "sbyte" when t is >= sbyte.MinValue and <= sbyte.MaxValue: converted = (sbyte)t; return true;
            case "byte" when t is >= byte.MinValue and <= byte.MaxValue: converted = (byte)t; return true;
            case "short" when t is >= short.MinValue and <= short.MaxValue: converted = (short)t; return true;
            case "ushort" when t is >= ushort.MinValue and <= ushort.MaxValue: converted = (ushort)t; return true;
            case "int" when t is >= int.MinValue and <= int.MaxValue: converted = (int)t; return true;
            case "uint" when t is >= uint.MinValue and <= uint.MaxValue: converted = (uint)t; return true;
            case "ulong" when t is >= 0.0 and < 18446744073709551616.0: converted = (ulong)t; return true;
            default: return false;
        }
    }

    private static bool TryEvalConstFloat(Expression expr, out double value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstFloat(p.Expression, out value);
            case PrimitiveExpression { Value: float or double or byte or sbyte or short or ushort or int or uint or long or ulong } pe:
                value = Convert.ToDouble(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstFloat(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = -uv; return true; }
                return false;
            case CastExpression c when c.Type is PrimitiveType pt && TryEvalConstFloat(c.Expression, out var cv):
                switch (pt.Keyword)
                {
                    case "float": value = (float)cv; return true;
                    case "double": value = cv; return true;
                    case "int" when double.IsFinite(cv) && Math.Truncate(cv) is >= int.MinValue and <= int.MaxValue:
                        value = (int)cv; return true;
                    case "uint" when double.IsFinite(cv) && Math.Truncate(cv) is >= uint.MinValue and <= uint.MaxValue:
                        value = (uint)cv; return true;
                    case "long" when double.IsFinite(cv) && Math.Truncate(cv) is >= -9223372036854775808.0 and < 9223372036854775808.0:
                        value = (long)cv; return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstFloat(b.Left, out var lv) && TryEvalConstFloat(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = lv + rv; return true;
                    case BinaryOperatorType.Subtract: value = lv - rv; return true;
                    case BinaryOperatorType.Multiply: value = lv * rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = lv / rv; return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static Expression UnwrapDiscard(Expression e) =>
        e is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } } a ? Unwrap(a.Right) : Unwrap(e);

    private static Expression UnwrapLdftn(Expression e) => e switch
    {
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" }, Arguments.Count: 1 } i => i.Arguments.Single(),
        CastExpression c => UnwrapLdftn(c.Expression),
        ParenthesizedExpression p => UnwrapLdftn(p.Expression),
        _ => e,
    };

    private static Expression Unwrap(Expression e) => e switch
    {
        ParenthesizedExpression p => Unwrap(p.Expression),
        CastExpression c => Unwrap(c.Expression),
        _ => e,
    };

    private static Expression UnwrapParens(Expression e) => e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    private static bool IsUnresolvedDelegatePtr(Expression first, Expression last) => last switch
    {
        DefaultValueExpression d => IsNintAstType(d.Type),
        CastExpression { Expression: PrimitiveExpression { Value: 0 } } c =>
            IsNintAstType(c.Type) || first is NullReferenceExpression,
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr } =>
            IsNintAstType(mr.TypeArguments.FirstOrDefault()),
        _ => false,
    };

    private static bool IsNintAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "nint" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "nint" or "IntPtr" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "IntPtr", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsSingleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "float" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Single" or "float" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Single", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsDoubleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "double" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Double" or "double" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Double", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsUnsafeTarget(Expression expr) => expr switch
    {
        TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0, Identifier: var id } } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        TypeReferenceExpression { Type: MemberType { TypeArguments.Count: 0, MemberName: var mn } } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        IdentifierExpression { TypeArguments.Count: 0, Identifier: var id } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        MemberReferenceExpression { TypeArguments.Count: 0, MemberName: var mn } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        _ => expr.ToString().EndsWith("Unsafe", StringComparison.Ordinal),
    };

    private static bool IsReinterpretCall(Expression e) => e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } };

    private static bool IsPrimitive(Expression e) =>
        e.Annotation<ResolveResult>()?.Type is { } t && t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double;

    private static bool IsAccessor(InvocationExpression call) =>
        call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true } or null;

    /// <summary>
    /// The receiver to spell after an accessor call is sugared into a member access. An accessor of an explicit
    /// interface implementation is only reachable through its interface, so the receiver keeps that cast — dropping it
    /// produces <c>obj.Prop</c> on a type that does not declare the property (CS1061).
    /// </summary>
    private static Expression AccessorTarget(InvocationExpression call, MemberReferenceExpression target)
    {
        var receiver = target.Target.Detach();
        if (call.Annotation<InvocationResolveResult>()?.Member is not IMethod { IsAccessor: true } accessor) return receiver;
        var owner = accessor.AccessorOwner as IMember ?? accessor;
        if (!owner.IsExplicitInterfaceImplementation && !accessor.IsExplicitInterfaceImplementation) return receiver;
        if (owner.DeclaringTypeDefinition is not { } declaring) return receiver;
        var simpleName = target.MemberName[(target.MemberName.IndexOf('_') + 1)..];
        foreach (var baseType in declaring.DirectBaseTypes)
        {
            if (baseType.Kind != TypeKind.Interface) continue;
            if (!baseType.GetMembers(m => m.Name == simpleName).Any()) continue;
            return new CastExpression(new TypeSystemAstBuilder().ConvertType(baseType), receiver);
        }
        return receiver;
    }

    private static bool SameGenericDefinition(AstType a, AstType b) =>
        a is SimpleType sa && b is SimpleType sb && sa.Identifier == sb.Identifier && sa.TypeArguments.Count == sb.TypeArguments.Count && sa.TypeArguments.Count > 0
        || a is MemberType ma && b is MemberType mb && ma.MemberName == mb.MemberName && ma.TypeArguments.Count == mb.TypeArguments.Count && ma.TypeArguments.Count > 0;

    private static void FoldDoubleUnaryMinus(SyntaxTree tree)
    {
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static e => e.Operator == UnaryOperatorType.Minus))
        {
            if (u.Parent is null) continue;
            var rawInner = UnwrapParens(u.Expression);
            if (rawInner is PrimitiveExpression pe)
            {
                Expression? folded = pe.Value switch
                {
                    sbyte v when v < 0 && v != sbyte.MinValue => new PrimitiveExpression(-v),
                    short v when v < 0 && v != short.MinValue => new PrimitiveExpression(-v),
                    int v when v < 0 && v != int.MinValue => new PrimitiveExpression(-v),
                    long v when v < 0 && v != long.MinValue => new PrimitiveExpression(-v),
                    float v when v < 0f => new PrimitiveExpression(-v),
                    double v when v < 0d => new PrimitiveExpression(-v),
                    _ => null,
                };
                if (folded is not null)
                {
                    u.ReplaceWith(folded);
                    continue;
                }
                if (u.Expression is not ParenthesizedExpression && pe.Value is int.MinValue or long.MinValue)
                    u.Expression = new ParenthesizedExpression(u.Expression.Detach());
            }
            else if (rawInner is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } innerMinus)
            {
                if (UnwrapParens(innerMinus.Expression) is PrimitiveExpression innerPe)
                    u.ReplaceWith(innerPe.Detach());
                else if (u.Expression is not ParenthesizedExpression)
                    u.Expression = new ParenthesizedExpression(innerMinus.Detach());
            }
        }
    }

    private static void FixDoubleToFloatAndThisAddress(SyntaxTree tree, in TreeFlags flags)
    {
        static bool CoerceDoubleLiteralToFloat(Expression expr, out Expression replacement)
        {
            if (expr is PrimitiveExpression { Value: double d })
            {
                replacement = new PrimitiveExpression((float)d);
                return true;
            }
            if (expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: double dn } })
            {
                replacement = new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression((float)dn));
                return true;
            }
            replacement = null!;
            return false;
        }

        var floatLocalNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (vds.Type is not PrimitiveType { Keyword: "float" }) continue;
            foreach (var v in vds.Variables)
            {
                floatLocalNames.Add(v.Name);
                if (!v.Initializer.IsNull && CoerceDoubleLiteralToFloat(v.Initializer, out var rep))
                    v.Initializer = rep;
            }
        }

        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign || assign.Right.IsNull) continue;
            var isFloatTarget = assign.Left.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.Single) == true
                || (assign.Left is IdentifierExpression id && floatLocalNames.Contains(id.Identifier));
            if (isFloatTarget && CoerceDoubleLiteralToFloat(assign.Right, out var rep))
                assign.Right = rep;
        }

        if (!flags.HasPointerSyntax) return;
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static x => x.Operator == UnaryOperatorType.AddressOf))
        {
            if (u.Parent is null || UnwrapParens(u.Expression) is not ThisReferenceExpression) continue;
            var enclosingTd = u.GetParent<TypeDeclaration>();
            if (enclosingTd is { ClassType: ClassType.Struct }) continue;

            AstNode cur = u;
            while (cur.Parent is ParenthesizedExpression pe) cur = pe;
            if (cur.Parent is CastExpression { Type: ComposedType { PointerRank: 1 } ptrType } cast)
            {
                AstNode afterCast = cast;
                while (afterCast.Parent is ParenthesizedExpression pe2) afterCast = pe2;
                if (afterCast.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref
                    && deref.Parent is not DirectionExpression
                    && !(deref.Parent is AssignmentExpression ae && ae.Left == deref))
                {
                    deref.ReplaceWith(new InvocationExpression(
                        new MemberReferenceExpression(
                            new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                            "Reinterpret",
                            ptrType.BaseType.Clone()),
                        new ThisReferenceExpression()));
                    continue;
                }
            }

            u.ReplaceWith(new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                    "Reinterpret",
                    new SimpleType("nint")),
                new ThisReferenceExpression()));
        }
    }

    private static void FoldReinterpretFloatLocals(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree, static m => !m.Body.IsNull))
        {
            var decls = new Dictionary<string, (VariableDeclarationStatement Stmt, VariableInitializer Init, bool IsDouble)>(StringComparer.Ordinal);
            foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
            {
                if (vds.Variables.Count != 1) continue;
                var v = vds.Variables.Single();
                var kw = (vds.Type as PrimitiveType)?.Keyword;
                if (kw is "int" or "long")
                    decls[v.Name] = (vds, v, kw == "long");
            }
            if (decls.Count == 0) continue;

            var writes = new Dictionary<string, List<(AssignmentExpression Assign, long Bits)>>(StringComparer.Ordinal);
            var reads = new Dictionary<string, List<(InvocationExpression Call, bool IsDouble)>>(StringComparer.Ordinal);
            var invalid = new HashSet<string>(StringComparer.Ordinal);

            foreach (var id in AstWalk.Collect<IdentifierExpression>(method.Body))
            {
                if (id.TypeArguments.Count > 0 || !decls.ContainsKey(id.Identifier)) continue;
                var name = id.Identifier;
                if (invalid.Contains(name)) continue;

                if (id.Parent is AssignmentExpression ae && ae.Left == id && ae.Operator == AssignmentOperatorType.Assign
                    && TryEvalConstInt(ae.Right, out var bits))
                {
                    (writes.TryGetValue(name, out var wl) ? wl : writes[name] = []).Add((ae, bits));
                    continue;
                }
                if (id.Parent is InvocationExpression inv && inv.Arguments.Count == 1 && inv.Arguments.Single() == id
                    && inv.Target is MemberReferenceExpression { MemberName: "Reinterpret" } mr
                    && mr.Target.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
                {
                    var ta = mr.TypeArguments.FirstOrDefault();
                    if (IsSingleAstType(ta) || IsDoubleAstType(ta))
                    {
                        (reads.TryGetValue(name, out var rl) ? rl : reads[name] = []).Add((inv, IsDoubleAstType(ta)));
                        continue;
                    }
                }
                invalid.Add(name);
            }

            foreach (var (name, (stmt, init, _)) in decls)
            {
                var rlist = reads.GetValueOrDefault(name);
                var wlist = writes.GetValueOrDefault(name);
                if (rlist is null || rlist.Count == 0 || wlist is null || wlist.Count == 0) continue;
                var toDouble = rlist[0].IsDouble;
                if (rlist.Any(r => r.IsDouble != toDouble)) continue;
                if (init.Initializer is not ({ IsNull: true } or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }))
                    continue;

                if (!invalid.Contains(name))
                {
                    var newType = new PrimitiveType(toDouble ? "double" : "float");
                    stmt.Type = newType;
                    if (init.Initializer is DefaultValueExpression dve)
                        dve.Type = newType.Clone();
                    else if (init.Initializer is PrimitiveExpression pe)
                        pe.ReplaceWith(new PrimitiveExpression(toDouble ? 0.0 : 0.0f));

                    foreach (var (ae, bits) in wlist)
                        ae.Right = toDouble
                            ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                            : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                    foreach (var (call, _) in rlist)
                        call.ReplaceWith(new IdentifierExpression(name));
                    continue;
                }

                // When the compiler reuses the local later (e.g. num3 = transforms.Length; after the switch in UiManager.Start),
                // promote only the prefix before the first non-const write if all reads in that prefix are Reinterpret calls.
                var order = new Dictionary<AstNode, int>();
                var seq = 0;
                AstWalk.ForEachNode(method.Body, n => order[n] = seq++);
                var lastReadPos = rlist.Max(r => order.GetValueOrDefault(r.Call, -1));
                var allRefs = AstWalk.Collect<IdentifierExpression>(method.Body, id => id.Identifier == name && id.TypeArguments.Count == 0).ToList();
                var cutoff = allRefs
                    .Where(id => id.Parent is AssignmentExpression a && a.Left == id && !wlist.Any(w => w.Assign == a))
                    .Select(id => order.GetValueOrDefault(id, int.MaxValue))
                    .DefaultIfEmpty(int.MaxValue)
                    .Min();
                if (cutoff <= lastReadPos) continue;
                if (allRefs.Any(id => order.GetValueOrDefault(id, int.MaxValue) < cutoff
                    && !(id.Parent is AssignmentExpression a && a.Left == id && wlist.Any(w => w.Assign == a))
                    && !(id.Parent is InvocationExpression inv && rlist.Any(r => r.Call == inv))))
                    continue;

                var preWrites = wlist.Where(w => order.GetValueOrDefault(w.Assign, int.MaxValue) < cutoff).ToList();
                if (preWrites.Count == 0) continue;
                var usedNames = decls.Keys.ToHashSet(StringComparer.Ordinal);
                var freshName = name + "Float";
                while (!usedNames.Add(freshName)) freshName += "_";
                var freshType = new PrimitiveType(toDouble ? "double" : "float");
                var freshDecl = new VariableDeclarationStatement(freshType, freshName, new DefaultValueExpression(freshType.Clone()));
                stmt.Parent?.InsertChildBefore(stmt, freshDecl, BlockStatement.StatementRole);
                foreach (var (ae, bits) in preWrites)
                {
                    ae.Left = new IdentifierExpression(freshName);
                    ae.Right = toDouble
                        ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                        : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                }
                foreach (var (call, _) in rlist)
                    call.ReplaceWith(new IdentifierExpression(freshName));
            }
        }
    }

    /// <summary>
    /// A cast between two value types neither of which converts to the other (<c>(MobModelParameter)genericValue</c>,
    /// <c>(int)keyValuePair</c>) is a reinterpretation of the same bytes. Numeric conversions are real conversions and
    /// are left alone.
    /// </summary>
    /// <summary>
    /// <c>Math.Round(0, 2, MidpointRounding.AwayFromZero)</c>: an integer constant makes the call ambiguous between the
    /// <c>decimal</c> and <c>double</c> overloads (CS0121), because the lift kept the native constant as an <c>int</c>.
    /// Every overload converts that constant the same way, so the literal is spelled as the <c>double</c> it came from.
    /// </summary>
    private static void DisambiguateMathRound(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Arguments.Count != 3) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Round" } rounding) continue;
            var callee = UnwrapParens(rounding.Target);
            if (callee is not (IdentifierExpression { Identifier: "Math" }
                or TypeReferenceExpression { Type: SimpleType { Identifier: "Math" } }
                or TypeReferenceExpression { Type: MemberType { MemberName: "Math" } })) continue;
            if (UnwrapParens(inv.Arguments.ElementAt(2)) is not MemberReferenceExpression { MemberName: "AwayFromZero" or "ToEven" or "ToZero" or "ToNegativeInfinity" or "ToPositiveInfinity" }) continue;
            var operand = UnwrapParens(inv.Arguments.ElementAt(0));
            // The constant may still be the lift's `default(int)` placeholder at this point.
            if (operand is not (PrimitiveExpression { Value: int or long }
                or DefaultValueExpression { Type: PrimitiveType { Keyword: "int" or "uint" or "long" or "ulong" or "short" or "byte" } })) continue;
            operand.ReplaceWith(new CastExpression(new PrimitiveType("double"), (Expression)operand.Clone()));
        }
    }

    /// <summary>
    /// <c>((Owner._Move_d__12)(object)this).__m__Finally1()</c>: the lifted <c>finally</c> body calls the compiler's cleanup
    /// method through a state-machine type, which is never emitted (CS0426). Those methods only release the enumerator
    /// temporaries the coroutine reconstruction already hoisted, so the leftover call is dropped.
    /// </summary>
    internal static void DropHiddenStateMachineCalls(SyntaxTree tree)
    {
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (stmt.Parent is null) continue;
            if (stmt.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: var name } target }) continue;
            if (!name.StartsWith("__m__Finally", StringComparison.Ordinal)) continue;
            if (UnwrapParens(target.Target) is not CastExpression cast) continue;
            var typeName = cast.Type is MemberType mt ? mt.MemberName : cast.Type is SimpleType st ? st.Identifier : null;
            if (typeName is null || !IsStateMachineTypeName(typeName)) continue;
            stmt.Remove();
        }
    }

    /// <summary>A compiler-generated state-machine type name (<c>&lt;Move&gt;d__12</c> as the lift spells it).</summary>
    private static bool IsStateMachineTypeName(string name)
    {
        var marker = name.IndexOf("_d__", StringComparison.Ordinal);
        return marker > 0 && marker + 4 < name.Length && name[(marker + 4)..].All(char.IsAsciiDigit);
    }

    /// <summary>
    /// A reinterpretation written as a pointer only to be dereferenced — <c>ref *(Vector3*)Reinterpret&lt;Vector3&gt;(x)</c> —
    /// dropped the address it started from: the value itself is reinterpreted, and a value cannot be cast to a pointer.
    /// The reference form is the same operation, and is what the dereference wanted.
    /// </summary>
    private static void RetargetValuePointerCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Type is not ComposedType { PointerRank: 1, BaseType: not PrimitiveType { Keyword: "void" } } pointer) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is not InvocationExpression inv)
            {
                var member = cast.Parent is ParenthesizedExpression paren ? paren.Parent : cast.Parent;
                if (operand is IdentifierExpression or ThisReferenceExpression
                    && operand.Annotation<ResolveResult>()?.Type.IsReferenceType == true
                    && member is PointerReferenceExpression { MemberName: "Dispose", Parent: InvocationExpression { Arguments.Count: 0 } dispose }
                    && dispose.Parent is ExpressionStatement statement
                    && dispose.Annotation<InvocationResolveResult>()?.Member is IMethod method
                    && method.DeclaringType.Name == "Enumerator"
                    && method.DeclaringType.DeclaringType?.FullName == "System.Collections.Generic.List")
                {
                    // The framework's List<T>.Enumerator.Dispose is empty. A folded call can inherit
                    // a stale reference register as this, which cannot address an enumerator.
                    statement.Remove();
                }
                continue;
            }
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret" } mr) continue;
            // (T*)Reinterpret<U>(x): the address of the reinterpreted value, not a cast of it. The pointer form keeps the
            // dereference that follows valid, including when the result is handed back by reference.
            var repl = new InvocationExpression(
                new MemberReferenceExpression(IntrinsicsTypeReference(), "AsPointer", pointer.BaseType.Clone()),
                inv.Arguments.Select(a => a.Detach()));
            if (inv.Annotation<ResolveResult>() is { } rr) repl.AddAnnotation(rr);
            cast.ReplaceWith(repl);
        }

        // NativeIntrinsics.Reinterpret<T>(x).field = v: the store was made into the reinterpreted object, so the same
        // reference form is what carries it.
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null) continue;
            var root = assign.Left;
            while (root is MemberReferenceExpression mr) root = mr.Target;
            if (root is not InvocationExpression inv) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } m) continue;
            if (ReferenceEquals(assign.Left, inv)) continue;
            if (m.Clone() is not MemberReferenceExpression target) continue;
            target.MemberName = "AsRef";
            inv.ReplaceWith(new InvocationExpression(target, inv.Arguments.Select(a => a.Detach())));
        }
    }

    /// <summary>
    /// A <c>ref</c>/<c>in</c> argument whose resolved overload takes the parameter by value (CS1615): the
    /// lifter resolved the call to a by-ref instantiation variant of shared generic code, but the printed
    /// source binds the by-value overload. Passing the variable by value is the source the native code was
    /// compiled from, so the direction wrapper is dropped.
    /// </summary>
    internal static void UnwrapRefArgumentsToValueParameters(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree).ToList())
        {
            var method = (inv.Target.Annotation<MemberResolveResult>()?.Member ?? inv.Target.GetSymbol()) as IMethod
                ?? ResolveMethodFallback(inv, compilation, enclosingNs);
            if (method is null) continue;
            if (method.Parameters.Count != inv.Arguments.Count) continue;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                if (inv.Arguments.ElementAt(i) is not DirectionExpression dir) continue;
                if (dir.FieldDirection is not (FieldDirection.Ref or FieldDirection.In)) continue;
                if (method.Parameters[i].Type.Kind != TypeKind.ByReference)
                {
                    dir.ReplaceWith(dir.Expression.Detach());
                    continue;
                }
                // The IL operand resolved to a by-ref instantiation variant of shared generic code whose
                // constraints the actual type arguments violate (e.g. Value: struct instantiated with a
                // class), while a by-value overload of the same shape exists: source-level overload
                // resolution at the printed call binds the by-value overload, so the ref wrapper is
                // CS1615 there. Unwrap only when the resolved variant's own constraints are violated.
                if (!ConstraintsViolated(method, inv)) continue;
                var byValueSibling = method.DeclaringTypeDefinition?.Methods.Any(other =>
                    !ReferenceEquals(other, method) && other.Name == method.Name
                    && other.Parameters.Count == method.Parameters.Count
                    && other.Parameters[i].Type.Kind != TypeKind.ByReference) == true;
                if (!byValueSibling) continue;
                dir.ReplaceWith(dir.Expression.Detach());
            }
        }
    }

    private static bool ConstraintsViolated(IMethod method, InvocationExpression inv)
    {
        for (var gi = 0; gi < method.TypeParameters.Count; gi++)
        {
            var gp = method.TypeParameters[gi];
            // Constructed method: TypeArguments are the substituted arguments. Open definition (fallback
            // resolution): infer the argument from the actual argument types at the call site.
            var ta = gi < method.TypeArguments.Count && method.TypeArguments[gi] is { } substituted
                && substituted.Kind != TypeKind.TypeParameter
                ? substituted
                : InferGenericArgument(method, gi, inv);
            if (ta is null) continue;
            if (gp.HasValueTypeConstraint && ta.IsReferenceType == true) return true;
            if (gp.HasReferenceTypeConstraint && ta.IsReferenceType == false && ta.Kind != TypeKind.TypeParameter) return true;
        }
        return false;
    }

    private static IType? InferGenericArgument(IMethod method, int genericIndex, InvocationExpression inv)
    {
        for (var pi = 0; pi < method.Parameters.Count && pi < inv.Arguments.Count; pi++)
        {
            var expr = inv.Arguments.ElementAt(pi);
            if (expr is DirectionExpression d) expr = d.Expression;
            var argType = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
            if (argType is null) continue;
            if (InferFromType(method.Parameters[pi].Type, argType, genericIndex) is { } found) return found;
        }
        return null;
    }

    private static IType? InferFromType(IType paramType, IType argType, int genericIndex)
    {
        switch (paramType)
        {
            case ByReferenceType br:
                return InferFromType(br.ElementType, argType, genericIndex);
            case ITypeParameter tp when tp.Index == genericIndex && tp.Owner is IMethod:
                return argType;
            case ParameterizedType pt when argType is ParameterizedType at:
                for (var i = 0; i < pt.TypeArguments.Count && i < at.TypeArguments.Count; i++)
                    if (InferFromType(pt.TypeArguments[i], at.TypeArguments[i], genericIndex) is { } found)
                        return found;
                return null;
            default:
                return null;
        }
    }

    private static IMethod? ResolveMethodFallback(InvocationExpression inv, ICompilation? compilation, string enclosingNs)
    {
        if (compilation is null || inv.Target is not MemberReferenceExpression mrt) return null;
        var typeName = mrt.Target switch
        {
            TypeReferenceExpression tre => DottedName(tre.Type),
            _ => null,
        };
        if (string.IsNullOrEmpty(typeName)) return null;
        var segments = typeName.Split('.');
        ITypeDefinition? def = null;
        for (var split = segments.Length - 1; split >= 1 && def is null; split--)
        {
            var ns = string.Join(".", segments.Take(split));
            var name = segments[^1];
            def = compilation.FindType(new TopLevelTypeName(ns, name))?.GetDefinition();
        }
        if (def is null && segments.Length == 1)
        {
            def = compilation.FindType(new TopLevelTypeName(enclosingNs, typeName))?.GetDefinition()
                ?? compilation.FindType(new TopLevelTypeName("", typeName))?.GetDefinition();
        }
        if (def is null) return null;
        var candidates = def.Methods.Where(m => m.Name == mrt.MemberName && m.Parameters.Count == inv.Arguments.Count).ToList();
        if (candidates.Count == 0) return null;
        // Prefer the overload whose by-ref-ness matches the printed direction arguments, if any.
        foreach (var cand in candidates)
        {
            var matches = true;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                var isRef = inv.Arguments.ElementAt(i) is DirectionExpression;
                var paramByRef = cand.Parameters[i].Type.Kind == TypeKind.ByReference;
                if (isRef != paramByRef) { matches = false; break; }
            }
            if (matches) return cand;
        }
        return candidates[0];
    }

    private static string? DottedName(AstType? type) => type switch
    {
        SimpleType s => s.Identifier,
        MemberType m => DottedName(m.Target) is { } head ? head + "." + m.MemberName : null,
        _ => null,
    };

    /// <summary>
    /// A <c>ref</c>/<c>out</c> argument must be an assignable variable, but a lifted native fallback hands over a value
    /// (<c>ref NativeIntrinsics.Reinterpret&lt;T&gt;(this)</c>). Materialize it in a local so the callee still sees a
    /// reference; only for a call that is a statement of its own, where the local has a scope to live in.
    /// </summary>
    internal static void MaterializeRefArguments(SyntaxTree tree)
    {
        var dirs = new List<DirectionExpression>();
        AstWalk.Collect(tree, static (DirectionExpression d) => d.FieldDirection is FieldDirection.Ref or FieldDirection.Out, dirs);
        if (dirs.Count == 0) return;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
        });
        var seq = 0;
        foreach (var dir in dirs)
        {
            if (dir.Parent is not InvocationExpression inv) continue;
            if (IsAssignableVariable(dir.Expression)) continue;
            // A call that is not the whole statement is reached through a condition or a nested expression; the temp
            // still has to be declared before the innermost statement inside a block that contains the call
            // (`else if (F(ref 0f))`: the declaration goes in front of the whole `if`, not of its `else` branch).
            // Only a literal is taken there: any other by-ref value is a reinterpret the later by-ref passes rewrite.
            var statement = inv.GetParent<Statement>();
            if (!(statement is ExpressionStatement es && es.Expression == inv) && dir.Expression is not PrimitiveExpression)
                continue;

            while (statement is not null && statement.Parent is not BlockStatement)
                statement = statement.Parent as Statement;
            if (statement is null || statement.Parent is not BlockStatement block) continue;
            Materialize(block, statement, dir, used, ref seq);
        }
    }

    private static void Materialize(BlockStatement block, Statement before, DirectionExpression argument,
        HashSet<string> used, ref int seq)
    {
        string name;
        do { name = "__ref" + ++seq; } while (!used.Add(name));
        block.InsertChildBefore(before, new VariableDeclarationStatement(new SimpleType("var"), name, argument.Expression.Detach()),
            BlockStatement.StatementRole);
        argument.Expression = new IdentifierExpression(name);
    }

    private static bool IsAssignableVariable(Expression e) => e switch
    {
        IdentifierExpression or IndexerExpression or DeclarationExpression => true,
        MemberReferenceExpression mr => mr.Target is not TypeReferenceExpression,
        ParenthesizedExpression p => IsAssignableVariable(p.Expression),
        _ => false,
    };

    /// <summary>True for expressions built entirely from native fallbacks (see <see cref="RetargetOpaqueCasts"/>).</summary>
    private static TypeReferenceExpression IntrinsicsTypeReference() =>
        new(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics"));

    private static void UnwrapReinterpretBool(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || !IsReinterpretCall(inv) || inv.Arguments.Count != 1) continue;
            var targetType = (inv.Target as MemberReferenceExpression)?.TypeArguments.FirstOrDefault();
            if (targetType is not PrimitiveType { Keyword: "int" or "uint" or "long" }) continue;
            if (UnwrapParens(inv.Arguments.Single()) is InvocationExpression innerInv
                && IsReinterpretCall(innerInv) && innerInv.Arguments.Count == 1
                && IsBoolZeroOneConditional(UnwrapParens(innerInv.Arguments.Single()), out _))
            {
                inv.ReplaceWith(innerInv.Arguments.Single().Detach());
            }
        }

        foreach (var cmp in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (cmp.Parent is null) continue;
            if (!TryEvalConstInt(cmp.Right, out var cmpVal) || cmpVal != 0) continue;
            var lhs = UnwrapParens(cmp.Left);
            Expression? innerCond = null;
            if (lhs is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } bitAnd
                && TryEvalConstInt(bitAnd.Right, out var mask) && mask == 1)
            {
                var andLeft = UnwrapParens(bitAnd.Left);
                if (IsBoolZeroOneConditional(andLeft, out var c1)) innerCond = c1;
                else if (andLeft is InvocationExpression rInv && IsReinterpretCall(rInv) && rInv.Arguments.Count == 1
                    && IsBoolZeroOneConditional(UnwrapParens(rInv.Arguments.Single()), out var c2))
                    innerCond = c2;
            }
            if (innerCond is null) continue;
            if (cmp.Operator == BinaryOperatorType.Equality)
            {
                var arg = innerCond.Detach();
                if (arg is BinaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    arg = new ParenthesizedExpression(arg);
                cmp.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Not, arg));
            }
            else
            {
                cmp.ReplaceWith(innerCond.Detach());
            }
        }

        static bool IsBoolZeroOneConditional(Expression e, out Expression cond)
        {
            if (e is ConditionalExpression ce && TryEvalConstInt(ce.TrueExpression, out var tv) && tv == 1
                && TryEvalConstInt(ce.FalseExpression, out var fv) && fv == 0)
            {
                cond = ce.Condition;
                return true;
            }
            cond = null!;
            return false;
        }
    }

    private static void StripRedundantZeroFieldStores(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                // Case A: `T x = default(T);` followed by `x.field = 0;`
                if (stmts[i] is VariableDeclarationStatement { Variables.Count: 1 } vds
                    && vds.Type is not ComposedType { HasRefSpecifier: true }
                    && vds.Variables.Single() is { Initializer: DefaultValueExpression } dv)
                {
                    var k = i + 1;
                    while (k < stmts.Count && IsZeroFieldStoreOn(stmts[k], dv.Name))
                    {
                        stmts[k].Remove();
                        k++;
                    }
                    i = k - 1;
                    continue;
                }

                // Case B: contiguous run of `x.field = 0;` directly before a statement passing `out x` with no other ref to `x`.
                if (TryGetZeroFieldStoreTarget(stmts[i], out var targetName))
                {
                    var end = i + 1;
                    while (end < stmts.Count && IsZeroFieldStoreOn(stmts[end], targetName))
                        end++;
                    if (end < stmts.Count && IsSoleOutParamUseInStatement(stmts[end], targetName))
                    {
                        for (var k = i; k < end; k++)
                            stmts[k].Remove();
                        i = end - 1;
                    }
                }
            }
        }

        static bool IsZeroFieldStoreOn(Statement s, string localName) =>
            TryGetZeroFieldStoreTarget(s, out var target) && target == localName;

        static bool TryGetZeroFieldStoreTarget(Statement s, out string localName)
        {
            localName = "";
            if (s is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs } })
                return false;
            if (!IsZeroLiteralExpr(rhs)) return false;
            Expression cur = mr;
            while (cur is MemberReferenceExpression m)
            {
                if (m.Annotation<MemberResolveResult>()?.Member is IProperty) return false;
                cur = m.Target;
            }
            if (cur is not IdentifierExpression rootId) return false;
            localName = rootId.Identifier;
            return true;
        }

        static bool IsZeroLiteralExpr(Expression e)
        {
            e = UnwrapParens(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0d or false or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                NullReferenceExpression => true,
                DefaultValueExpression => true,
                CastExpression c => IsZeroLiteralExpr(c.Expression),
                MemberReferenceExpression { MemberName: "None" or "Empty" } mr when mr.Annotation<MemberResolveResult>()?.Member is IField { IsConst: true } f && f.GetConstantValue() is 0 => true,
                _ => false,
            };
        }

        static bool IsSoleOutParamUseInStatement(Statement stmt, string localName)
        {
            Expression? headExpr = stmt switch
            {
                IfElseStatement ifs => ifs.Condition,
                ExpressionStatement es => es.Expression,
                ReturnStatement rs => rs.Expression,
                VariableDeclarationStatement vd => vd.Variables.FirstOrDefault()?.Initializer,
                _ => null,
            };
            if (headExpr is null || headExpr.IsNull) return false;
            var ids = AstWalk.Collect<IdentifierExpression>(headExpr, id => id.Identifier == localName);
            return ids.Count == 1
                && ids[0].Parent is DirectionExpression { FieldDirection: FieldDirection.Out };
        }
    }

    private static void HoistRefAssignTargetLocals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign
                || assign.Left is not IdentifierExpression refId
                || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: var refTarget })
                continue;

            var cur = UnwrapParens(refTarget);
            while (cur is MemberReferenceExpression mr)
                cur = UnwrapParens(mr.Target);
            if (cur is not IdentifierExpression targetId) continue;

            var refDecl = FindEnclosingVarDecl(assign, refId.Identifier);
            var targetDecl = FindEnclosingVarDecl(assign, targetId.Identifier);
            if (refDecl?.Parent is not BlockStatement refBlock || targetDecl?.Parent is not BlockStatement targetBlock)
                continue;
            if (!targetBlock.Ancestors.Contains(refBlock) || targetDecl.Variables.Count != 1)
                continue;

            var targetVar = targetDecl.Variables.Single();
            if (refBlock.Statements.OfType<VariableDeclarationStatement>()
                .Any(v => v.Variables.Any(vi => vi.Name == targetVar.Name)))
                continue;

            var anchor = targetBlock.AncestorsAndSelf.OfType<Statement>().FirstOrDefault(s => s.Parent == refBlock)
                ?? refBlock.Statements.FirstOrDefault();
            if (targetVar.Initializer.IsNull || targetVar.Initializer is DefaultValueExpression)
            {
                targetDecl.Remove();
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, targetDecl);
                else refBlock.Statements.Add(targetDecl);
            }
            else
            {
                var init = targetVar.Initializer.Detach();
                var hoisted = new VariableDeclarationStatement(
                    targetDecl.Type.Clone(), targetVar.Name, new DefaultValueExpression(targetDecl.Type.Clone()));
                targetDecl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(targetVar.Name), init)));
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, hoisted);
                else refBlock.Statements.Add(hoisted);
            }
        }

        static VariableDeclarationStatement? FindEnclosingVarDecl(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds;
                }
            }
            return null;
        }
    }

    private static void StripImmutableKeyValuePairFieldStores(SyntaxTree tree)
    {
        foreach (var es in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (es.Parent is null
                || es.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression lhs })
                continue;

            var hitImmutableKvpValue = false;
            for (var cur = UnwrapParens(lhs.Target); cur is MemberReferenceExpression mr; cur = UnwrapParens(mr.Target))
            {
                if (mr.MemberName != "Value") continue;
                if (mr.Annotation<MemberResolveResult>()?.Member is IProperty { DeclaringTypeDefinition.Name: "KeyValuePair", ReturnType.IsReferenceType: false }
                    || (mr.Target is IdentifierExpression tid && IsKeyValuePairLocal(mr, tid.Identifier)))
                {
                    hitImmutableKvpValue = true;
                    break;
                }
            }
            if (hitImmutableKvpValue) es.Remove();
        }

        static bool IsKeyValuePairLocal(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds.Type is SimpleType { Identifier: "KeyValuePair" }
                                or MemberType { MemberName: "KeyValuePair" };
                }
            }
            return false;
        }
    }
}
