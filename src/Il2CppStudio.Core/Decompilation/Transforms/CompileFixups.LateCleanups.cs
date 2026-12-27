using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    internal static void ApplyLateCleanups(SyntaxTree tree, ICompilation? compilation = null)
    {
        RewriteLateIntrinsics(tree);
        DropZeroByteCopyBlockUnaligned(tree);
        SanitizeInaccessiblePointerAndByRefNodes(tree);
        StripRedundantZeroFieldStores(tree);
        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        CastFixups.RetargetArrayStoreCasts(tree);
        DeclareUndeclaredAssignedLocals(tree);
        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, compilation);
        LocalTypeNarrowing.RewriteStateMachineBackPointerReads(tree, compilation);
        SpellStructNegationAsUnaryMinus(tree);
        RetargetKeyValuePairCasts(tree);
        SpellSwitchLabelsInGoverningType(tree);
        CastFixups.RetargetDelegateCastLambdaParameters(tree);
        BindingRepair.Apply(tree, compilation);
        RewriteMissingCorlibApis(tree, compilation);
        RepairBoolLiteralNullableMembers(tree);
        RepairOutVarUseBeforeDeclaration(tree);
        RepairCallNativeArguments(tree);
        RepairUndeclaredSiblingLocals(tree);
        RemoveUnbindableStructLayoutAttributes(tree, compilation);
    }

    /// <summary>
    /// The decompiler synthesizes <c>[StructLayout]</c> from metadata layout flags even when
    /// the reference corlib was stripped of <c>StructLayoutAttribute</c> itself (CS0246) —
    /// exactly the compiler-generated static-array-init structs. When the compilation cannot
    /// bind the attribute type, drop the synthesized attribute; the layout it described is
    /// already unrecoverable data-blob residue, not semantics the output can keep.
    /// </summary>
    internal static void RemoveUnbindableStructLayoutAttributes(SyntaxTree tree, ICompilation? compilation)
    {
        if (compilation is not null
            && compilation.FindType(new FullTypeName("System.Runtime.InteropServices.StructLayoutAttribute")).Kind != TypeKind.Unknown)
            return;
        foreach (var section in AstWalk.Collect<AttributeSection>(tree))
        {
            foreach (var attr in section.Attributes.ToList())
            {
                var name = attr.Type?.ToString() ?? "";
                if (name is "StructLayout" or "StructLayoutAttribute"
                    || name.EndsWith(".StructLayout", StringComparison.Ordinal)
                    || name.EndsWith(".StructLayoutAttribute", StringComparison.Ordinal))
                    attr.Remove();
            }
            if (section.Attributes.Count == 0 && section.Parent is not null)
                section.Remove();
        }
    }

    /// <summary>
    /// <c>CallNative(name, a0..a3)</c> takes <c>long</c> slots. A by-ref
    /// wrapper around a native handle (<c>ref handle</c>, CS1503) or a bare
    /// <c>IntPtr</c>/interface value in a slot does not bind; the bits are
    /// what the native call received, so spell the conversion the lift had:
    /// explicit cast for <c>IntPtr</c>, reinterpretation for a reference.
    /// </summary>
    internal static void RepairCallNativeArguments(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "CallNative" }) continue;
            var args = inv.Arguments.ToList();
            for (var i = 1; i < args.Count; i++)
            {
                var arg = args[i];
                if (arg is DirectionExpression dir)
                {
                    var inner = dir.Expression.Detach();
                    arg.ReplaceWith(IsNativeHandleExpr(inner)
                        ? new CastExpression(new PrimitiveType("long"), inner)
                        : NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), inner));
                }
                else if (IsNativeHandleExpr(UnwrapParens(arg)))
                {
                    arg.ReplaceWith(new CastExpression(new PrimitiveType("long"), arg.Detach()));
                }
                else if (UnwrapParens(arg).Annotation<ResolveResult>()?.Type is { IsReferenceType: true } refType
                    && !refType.IsKnownType(KnownTypeCode.String))
                {
                    arg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), arg.Detach()));
                }
            }
        }

        static bool IsNativeHandleExpr(Expression expr)
        {
            var type = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
            if (type is not null)
                return type.IsKnownType(KnownTypeCode.IntPtr) || type.IsKnownType(KnownTypeCode.UIntPtr);
            if (expr is not IdentifierExpression id) return false;
            for (AstNode? n = expr.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier))
                            return vds.Type is SimpleType { Identifier: "IntPtr" or "UIntPtr" }
                                or PrimitiveType { Keyword: "nint" or "nuint" };
                if (n is MethodDeclaration m)
                    return m.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type
                        is SimpleType { Identifier: "IntPtr" or "UIntPtr" }
                        or PrimitiveType { Keyword: "nint" or "nuint" };
            }
            return false;
        }
    }

    /// <summary>
    /// A read of a numbered local that was never declared (<c>euler5</c> beside
    /// a declared <c>euler2</c>, CS0103): the declaration was lost, not the
    /// value. Declare it at the top of the enclosing block with the sibling's
    /// type and a visible native placeholder initializer — inventing a
    /// default or renaming the read to the sibling would fabricate semantics.
    /// </summary>
    internal static void RepairUndeclaredSiblingLocals(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree))
        {
            if (method.Body is null) continue;
            var declared = new Dictionary<string, AstType>(StringComparer.Ordinal);
            foreach (var p in method.Parameters) if (p.Name is { } pn && p.Type is { } pt) declared[pn] = pt;
            foreach (var vds in method.Descendants.OfType<VariableDeclarationStatement>())
                foreach (var v in vds.Variables) declared.TryAdd(v.Name, vds.Type);
            foreach (var d in method.Descendants.OfType<DeclarationExpression>())
                if (d.Designation is SingleVariableDesignation svd) declared.TryAdd(svd.Identifier, d.Type);
            var fieldNames = method.GetParent<TypeDeclaration>()?.Members
                .SelectMany(m => m switch
                {
                    FieldDeclaration f => f.Variables.Select(v => v.Name),
                    PropertyDeclaration p => [p.Name],
                    MethodDeclaration mm => [mm.Name],
                    EventDeclaration e => [e.Name],
                    _ => Enumerable.Empty<string>(),
                }).ToHashSet(StringComparer.Ordinal) ?? [];

            var missing = new Dictionary<string, (AstType Type, IdentifierExpression FirstUse)>(StringComparer.Ordinal);
            foreach (var id in method.Descendants.OfType<IdentifierExpression>())
            {
                var name = id.Identifier;
                if (declared.ContainsKey(name) || fieldNames.Contains(name) || missing.ContainsKey(name)) continue;
                if (id.Annotation<MemberResolveResult>() is not null || id.Annotation<LocalResolveResult>() is not null) continue;
                if (id.Parent is MemberReferenceExpression mr && mr.Target == id) continue;
                if (id.Parent is InvocationExpression inv && inv.Target == id) continue;
                if (id.Parent is AssignmentExpression assign && assign.Left == id) continue;
                var stem = name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
                if (stem.Length == name.Length || stem.Length == 0) continue;
                var sibling = declared.FirstOrDefault(kv =>
                    kv.Key.Length > stem.Length && kv.Key.StartsWith(stem, StringComparison.Ordinal)
                    && kv.Key[stem.Length..].All(char.IsDigit));
                if (sibling.Key is null) continue;
                missing[name] = (sibling.Value, id);
            }

            foreach (var (name, (type, firstUse)) in missing)
            {
                var block = firstUse.Ancestors.OfType<BlockStatement>().FirstOrDefault();
                if (block is null) continue;
                var stmt = block.Statements.FirstOrDefault(s => s.DescendantsAndSelf.Contains(firstUse));
                if (stmt is null) continue;
                var declaration = new VariableDeclarationStatement(type.Clone(), name,
                    NativeIntrinsicsAst.Reinterpret(type.Clone(),
                        new InvocationExpression(NativeIntrinsicsAst.Member("Asm"), new PrimitiveExpression(name))));
                block.Statements.InsertBefore(stmt, declaration);
            }
        }
    }

    /// <summary>
    /// A raw-bits nullable read whose source folded to a bool literal prints as
    /// <c>false.HasValue</c> / <c>true.value</c> (CS1061): the literal is the
    /// nullable's storage bits, not a bool value. Restore the reinterpretation
    /// the bits came from — <c>Reinterpret&lt;bool?&gt;(false).HasValue</c> is
    /// false and <c>Reinterpret&lt;bool?&gt;(true).HasValue</c> is true with a
    /// false value, exactly the packed bytes. A bool-to-nullable conversion
    /// would invent a value the native code never had.
    /// </summary>
    internal static void RepairBoolLiteralNullableMembers(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || mr.MemberName is not ("HasValue" or "Value" or "value")) continue;
            if (UnwrapParens(mr.Target) is not PrimitiveExpression { Value: bool }) continue;
            var nullableBool = new ComposedType { BaseType = new PrimitiveType("bool"), HasNullableSpecifier = true };
            if (mr.Target is { } target) mr.Target = NativeIntrinsicsAst.Reinterpret(nullableBool, target.Detach());
        }
    }

    /// <summary>
    /// <c>value &amp; TryGet(key, out var value)</c> uses the out variable before
    /// its declaration point (CS0841). For a commutative operator whose left
    /// operand is a pure read of exactly that variable, swapping the operands
    /// declares it first and preserves the value; the native evaluation order
    /// must have produced the variable before reading it.
    /// </summary>
    internal static void RepairOutVarUseBeforeDeclaration(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null) continue;
            if (bin.Operator is not (BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr
                or BinaryOperatorType.ExclusiveOr or BinaryOperatorType.Equality
                or BinaryOperatorType.InEquality)) continue;
            if (bin.Right is null) continue;
            var declared = bin.Right.DescendantsAndSelf.OfType<DeclarationExpression>()
                .Select(d => d.Designation).OfType<SingleVariableDesignation>()
                .Select(d => d.Identifier).ToHashSet(StringComparer.Ordinal);
            if (declared.Count == 0) continue;
            var left = UnwrapParens(bin.Left);
            var readName = left switch
            {
                IdentifierExpression id => id.Identifier,
                CastExpression { Expression: var inner } when UnwrapParens(inner) is IdentifierExpression cid => cid.Identifier,
                _ => null,
            };
            if (readName is null || !declared.Contains(readName)) continue;
            if (bin.Left is null || bin.Right is null) continue;
            var newLeft = bin.Right.Detach();
            var newRight = bin.Left.Detach();
            bin.Left = newLeft;
            bin.Right = newRight;
        }
    }

    internal static void RewriteMissingCorlibApis(SyntaxTree tree, ICompilation? compilation)
    {
        if (compilation is null || compilation.FindType(KnownTypeCode.Object).Kind == TypeKind.Unknown)
            return;
        var hasSingleToInt32 = HasStaticCorlibMethod(compilation, "System.BitConverter", "SingleToInt32Bits", 1);
        var hasInt32ToSingle = HasStaticCorlibMethod(compilation, "System.BitConverter", "Int32BitsToSingle", 1);
        var hasGetUninitialized = HasStaticCorlibMethod(compilation, "System.Runtime.CompilerServices.RuntimeHelpers", "GetUninitializedObject", 1);
        if (hasSingleToInt32 && hasInt32ToSingle && hasGetUninitialized)
            return;
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1 || inv.Target is not MemberReferenceExpression mr)
                continue;
            var replace = (!hasSingleToInt32 && mr.MemberName == "SingleToInt32Bits"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasInt32ToSingle && mr.MemberName == "Int32BitsToSingle"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasGetUninitialized && mr.MemberName == "GetUninitializedObject"
                    && IsCorlibTypeTarget(mr.Target, "System.Runtime.CompilerServices.RuntimeHelpers", "RuntimeHelpers"));
            if (replace)
                mr.Target = CorlibPolyfillsTypeRef();
        }
    }

    private static bool HasStaticCorlibMethod(ICompilation compilation, string fullTypeName, string methodName, int arity)
    {
        var type = compilation.FindType(new FullTypeName(fullTypeName));
        return type.Kind != TypeKind.Unknown
            && type.GetMethods(m => m.IsStatic && m.Name == methodName && m.Parameters.Count == arity).Any();
    }

    private static TypeReferenceExpression CorlibPolyfillsTypeRef() =>
        new(new MemberType(
            new MemberType(
                new MemberType(new SimpleType("global"), "Il2CppStudio") { IsDoubleColon = true },
                "Native"),
            "CorlibPolyfills"));

    private static bool IsCorlibTypeTarget(Expression target, string fullName, string simpleName)
    {
        if (target.Annotation<TypeResolveResult>()?.Type.FullName == fullName)
            return true;
        var text = target.ToString();
        return text == simpleName
            || text == fullName
            || text == "global::" + fullName;
    }

    private static void SanitizeInaccessiblePointerAndByRefNodes(SyntaxTree tree)
    {
        foreach (var ct in AstWalk.Collect<ComposedType>(tree))
        {
            if (ct.Parent is null || ct.PointerRank == 0) continue;
            var baseStr = ct.BaseType.ToString();
            if (baseStr.StartsWith("global::Interop.", StringComparison.Ordinal)
                || baseStr.StartsWith("Interop.", StringComparison.Ordinal))
            {
                if (ct.Parent is CastExpression ce && ce.Parent is AssignmentExpression)
                    ce.ReplaceWith(new NullReferenceExpression());
                else
                    ct.BaseType = new PrimitiveType("void");
            }
        }
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null || call.Arguments.Count != 1) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret" or "AsRef", TypeArguments.Count: 1 } mr) continue;
            var rawArg = call.Arguments.Single();
            var unwrappedArg = UnwrapParens(rawArg);
            if (NativeIntrinsicsAst.IsTarget(mr.Target))
            {
                if (unwrappedArg is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var addrTarget })
                {
                    rawArg.ReplaceWith(UnwrapParens(addrTarget).Detach());
                    continue;
                }
                if ((unwrappedArg.Annotation<ResolveResult>()?.Type ?? unwrappedArg.Annotation<LocalResolveResult>()?.Type)?.Kind == TypeKind.Pointer)
                {
                    rawArg.ReplaceWith(new CastExpression(new PrimitiveType("long"), unwrappedArg.Detach()));
                    continue;
                }
            }
            if (mr.MemberName != "Reinterpret") continue;
            var arg = unwrappedArg;
            if (arg is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                arg = UnwrapParens(objCast.Expression);
            var t = arg.Annotation<ResolveResult>()?.Type ?? arg.Annotation<LocalResolveResult>()?.Type;
            var isByRefLike = t?.FullName == "System.ByReference" || t?.Name == "ByReference" || t?.Name == "ByReference`1";
            if (!isByRefLike && arg is MemberReferenceExpression argMr)
            {
                var ft = (argMr.GetSymbol() as IField)?.ReturnType ?? (argMr.GetSymbol() as IProperty)?.ReturnType;
                isByRefLike = ft?.Name is "ByReference" or "ByReference`1";
            }
            // Never fabricate `default(T)` for an assignment-position carrier update the
            // decomposition in ReinterpretFixups declined (unknown layout / non-numeric value):
            // an honest visible reinterpret compiles as residue; a fabricated zero silently
            // destroys the pointer advance. Everywhere else the value is unrecoverable and
            // `default(T)` is the established honest placeholder.
            var inCarrierAssignment = call.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } a
                && a.Right == call
                && (a.Left is IdentifierExpression or MemberReferenceExpression);
            if (isByRefLike && !inCarrierAssignment)
                call.ReplaceWith(new DefaultValueExpression(mr.TypeArguments.First().Clone()));
        }
    }

    private static bool TryRewriteIntrinsicCall(InvocationExpression call)
    {
        if (call.Target is IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } && call.Arguments.Count == 1)
        {
            call.ReplaceWith(call.Arguments.Single().Detach());
            return true;
        }
        if (call.Arguments.Count != 0 || call.Target is not MemberReferenceExpression target) return false;
        var name = target.MemberName;
        var isOne = name.EndsWith("One", StringComparison.Ordinal);
        if (name is "get_Zero" or "get_One" or "Zero" or "One"
            && UnwrapParens(target.Target) is CastExpression cast
            && TryCreateINumberBaseLiteral(cast.Type, isOne, out var literal))
        {
            call.ReplaceWith(literal);
            return true;
        }
        if (!name.Contains("INumberBase<", StringComparison.Ordinal)
            || !(name.EndsWith(".get_Zero", StringComparison.Ordinal) || name.EndsWith(".get_One", StringComparison.Ordinal)
                || name.EndsWith(".Zero", StringComparison.Ordinal) || name.EndsWith(".One", StringComparison.Ordinal))
            || !TryCreateINumberBaseLiteralFromExplicitName(target.Target, name, isOne, out var explicitLiteral)) return false;
        call.ReplaceWith(explicitLiteral);
        return true;
    }

    private static void RewriteLateIntrinsics(SyntaxTree tree)
    {
        var invocations = new List<InvocationExpression>();
        var members = new List<MemberReferenceExpression>();
        AstWalk.ForEachNode(tree, node =>
        {
            if (node is InvocationExpression { Arguments.Count: 0 }
                or InvocationExpression { Arguments.Count: 1, Target: IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } })
                invocations.Add((InvocationExpression)node);
            else if (node is MemberReferenceExpression { MemberName: "Zero" or "One" } member)
                members.Add(member);
        });
        foreach (var call in invocations)
            if (call.Parent is not null) TryRewriteIntrinsicCall(call);
        foreach (var mr in members)
        {
            if (mr.Parent is null or InvocationExpression) continue;
            if (UnwrapParens(mr.Target) is CastExpression { Type: var numInterfaceType }
                && TryCreateINumberBaseLiteral(numInterfaceType, mr.MemberName == "One", out var numLiteral))
            {
                mr.ReplaceWith(numLiteral);
            }
        }
        FixCanonMemberTypes(tree);
    }

    private static void FixCanonMemberTypes(SyntaxTree tree)
    {
        var memberTypes = new List<MemberType>();
        var simpleTypes = new List<SimpleType>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is MemberType mt) memberTypes.Add(mt);
            else if (n is SimpleType st) simpleTypes.Add(st);
        });
        foreach (var mt in memberTypes)
        {
            if (mt.Parent is null || mt.MemberName != "__Canon") continue;
            mt.ReplaceWith(new PrimitiveType("object"));
        }
        foreach (var st in simpleTypes)
        {
            if (st.Parent is null || st.Identifier != "__Canon") continue;
            st.ReplaceWith(st.Slot == Slots.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void DropZeroByteCopyBlockUnaligned(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is not ExpressionStatement copyEs) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "CopyBlockUnaligned" } target) continue;
            if (call.Arguments.Count != 3 || !IsUnsafeTarget(target.Target)) continue;
            if (IsZeroByteCount(call.Arguments.ElementAt(2), copyEs))
                copyEs.Remove();
        }
    }

    private static bool IsZeroByteCount(Expression sizeArg, Statement atStmt)
    {
        static Expression? UnwrapCasts(Expression? e)
        {
            while (true)
            {
                e = UnwrapParens(e);
                if (e is CastExpression ce) { e = ce.Expression; continue; }
                return e;
            }
        }
        static bool IsZeroExpr(Expression? e)
        {
            e = UnwrapCasts(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0u or 0L or 0UL or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } m => IsZeroExpr(m.Left) || IsZeroExpr(m.Right),
                _ => false,
            };
        }
        var unwrapped = UnwrapCasts(sizeArg);
        if (IsZeroExpr(unwrapped)) return true;
        if (unwrapped is not IdentifierExpression id) return false;
        for (var prev = atStmt.PrevSibling; prev is not null; prev = prev.PrevSibling)
        {
            if (prev is VariableDeclarationStatement vds)
            {
                foreach (var v in vds.Variables)
                {
                    if (v.Name == id.Identifier)
                        return v.Initializer is not null && IsZeroExpr(v.Initializer);
                }
            }
            else if (prev is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs } assign }
                && lhs.Identifier == id.Identifier)
            {
                return IsZeroExpr(assign.Right);
            }
        }
        return false;
    }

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

}
