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
    /// <summary>
    /// A <c>ref</c>/<c>out</c>/<c>in</c> argument with an explicit direction keyword must be an assignable variable,
    /// but a lifted native fallback hands over a value (<c>ref NativeIntrinsics.Reinterpret&lt;T&gt;(this)</c>,
    /// <c>in new Vector3(...)</c>). Materialize it in a local so the callee still sees a reference; only for a call
    /// that is a statement of its own, where the local has a scope to live in.
    ///
    /// When the original expression denotes storage (a member, indexer or identifier),
    /// the temp is only used when the callee's writes can be copied back into that storage
    /// right after the enclosing statement; otherwise materialization is refused and the
    /// original by-ref expression stays visible instead of silently losing the writes.
    /// A plain value expression has no storage to lose, so its temp is the spill slot.
    /// An <c>in</c> argument cannot be written through, so a copy needs no copy-back.
    /// </summary>
    internal static void MaterializeRefArguments(SyntaxTree tree, bool materializeAllNonAssignable = false, ICompilation? compilation = null)
    {
        var dirs = new List<DirectionExpression>();
        AstWalk.Collect(tree, static (DirectionExpression d) => d.FieldDirection is FieldDirection.Ref or FieldDirection.Out or FieldDirection.In, dirs);
        if (dirs.Count == 0) return;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
        });
        var seq = 0;
        for (var i = dirs.Count - 1; i >= 0; i--)
        {
            var dir = dirs[i];
            if (dir.Parent is null) continue;
            while (dir.Expression is DirectionExpression nested && nested.FieldDirection == dir.FieldDirection
                && nested.Expression is { } nestedExpression)
                dir.Expression = nestedExpression.Detach();
            Expression? host = dir.Parent switch
            {
                InvocationExpression inv => inv,
                NamedArgumentExpression nae when nae.Parent is InvocationExpression ninv => ninv,
                NamedArgumentExpression nae when nae.Parent is ObjectCreateExpression noce => noce,
                ObjectCreateExpression oce => oce,
                _ => null,
            };
            if (host is null)
            {
                if (dir.FieldDirection == FieldDirection.In && !IsAssignableVariable(dir.Expression))
                    dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }
            // An erased by-ref placeholder over an object local
            // (`out AsRef<T>(value)` where value is object) aliases that
            // local's slot: the callee parameter is out object, so spelling
            // the local itself is exact and needs no materialized ref temp
            // whose type (ref T) cannot bind to out object (CS1503). A
            // receiver cast to the erased generic instantiation
            // (`(Dictionary<string, T>)(object)dic`) unwraps with it when
            // the receiver's declared type is the object instantiation.
            if (dir.FieldDirection is FieldDirection.Out or FieldDirection.Ref
                && UnwrapParens(dir.Expression) is InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: "AsRef", TypeArguments.Count: 1 } asRefTarget,
                      Arguments.Count: 1 } asRefCall
                && NativeIntrinsicsAst.IsTarget(asRefTarget.Target)
                && UnwrapParens(asRefCall.Arguments.Single()) is IdentifierExpression objectLocal
                && DeclaredTypeTextFor(host, objectLocal.Identifier) is "object" or "System.Object")
            {
                if (host is InvocationExpression hostInv
                    && hostInv.Target is MemberReferenceExpression hostMember
                    && UnwrapParens(hostMember.Target) is CastExpression receiverCast
                    && UnwrapParens(receiverCast.Expression) is CastExpression { Type: PrimitiveType { Keyword: "object" } } objectCast
                    && UnwrapParens(objectCast.Expression) is IdentifierExpression receiverLocal
                    && DeclaredTypeTextFor(host, receiverLocal.Identifier) is { } receiverDeclared
                    && receiverCast.Type.ToString().Replace(
                        asRefTarget.TypeArguments.Single().ToString(), "object", StringComparison.Ordinal)
                        == receiverDeclared)
                    hostMember.Target = receiverLocal.Detach();
                dir.Expression = objectLocal.Detach();
                continue;
            }
            // A member/indexer chain rooted at a readonly variable (`in` parameter, foreach iteration
            // variable, using resource, or `ref readonly` local) is not assignable by ref (CS8329/CS8330),
            // and a copy-back assignment into it would not bind either, so a writable by-ref
            // argument rooted there is left visible rather than copied into a temp whose
            // writes would be lost.
            // A readonly-rooted byref forwarded as ref/out (CS8329) keeps
            // its aliasing through Unsafe.AsRef(in slot), which returns a
            // mutable reference to the same storage; no temp copy.
            if (dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                && TryWrapReadonlyRef(dir, compilation))
                continue;
            var readonlyRef = dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                && IsReadonlyRooted(dir.Expression, compilation);
            if (!readonlyRef && IsAssignableVariable(dir.Expression)) continue;
            var storageCopyBack = dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                && IsStorageExpression(dir.Expression);
            if (storageCopyBack && (readonlyRef || !CanCopyBackTo(dir.Expression))) continue;
            // A call that is not the whole statement is reached through a condition or a nested expression; the temp
            // still has to be declared before the innermost statement inside a block that contains the call
            // (`else if (F(ref 0f))`: the declaration goes in front of the whole `if`, not of its `else` branch).
            // Only a literal is taken there: any other by-ref value is a reinterpret the later by-ref passes rewrite.
            var statement = FindOwnScopeStatement(host, out var expressionLambda);
            var wholeStatement = statement is ExpressionStatement es && es.Expression == host;
            // Copy-back lands after the enclosing statement, so it is only exact when the
            // call is that whole statement: nested in a larger expression, a later read in
            // the same expression would still see the pre-call value, and in a condition or
            // return there is no point after the call that always runs before the value is
            // observed. Refuse those instead of losing or delaying the write.
            if (storageCopyBack && !wholeStatement) continue;
            if (!wholeStatement && dir.Expression is not (PrimitiveExpression or NullReferenceExpression or DefaultValueExpression) && !readonlyRef
                && !(materializeAllNonAssignable && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out && dir.Expression is not NullReferenceExpression))
            {
                // An `in` parameter accepts a plain expression (the compiler makes its own
                // temporary), so where no hoisted local can be declared the wrapper is dropped.
                if (dir.FieldDirection == FieldDirection.In) dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }

            if (statement is null && expressionLambda is not null
                && !ConditionTools.UnderShortCircuit(host, expressionLambda.Body)
                && TryExpandExpressionLambdaToBlock(expressionLambda))
                statement = host.GetParent<Statement>();

            while (statement is not null && statement.Parent is not BlockStatement)
                statement = statement.Parent as Statement;
            if (statement is null || statement.Parent is not BlockStatement block)
            {
                if (dir.FieldDirection == FieldDirection.In) dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }
            var copyBackTarget = storageCopyBack
                ? (Expression)UnwrapParens(dir.Expression).Clone()
                : null;
            var tempName = Materialize(block, statement, dir, used, ref seq, compilation);
            if (copyBackTarget is not null)
                block.Statements.InsertAfter(statement, new ExpressionStatement(
                    new AssignmentExpression(copyBackTarget, new IdentifierExpression(tempName))));
        }
    }

    private static string? DeclaredTypeTextFor(Expression host, string name)
    {
        var method = host.GetParent<MethodDeclaration>();
        var ctor = host.GetParent<ConstructorDeclaration>();
        var parameters = method?.Parameters ?? ctor?.Parameters;
        if (parameters is null) return null;
        var parameter = parameters.FirstOrDefault(p => p.Name == name);
        if (parameter is not null) return parameter.Type?.ToString();
        return (method as AstNode ?? ctor)!.Descendants.OfType<VariableDeclarationStatement>()
            .FirstOrDefault(v => v.Variables.Any(x => x.Name == name))?.Type?.ToString();
    }

    /// <summary>True when the expression denotes storage a callee could write through a
    /// by-ref parameter, as opposed to a plain value with no home to write back to.</summary>
    private static bool IsStorageExpression(Expression e) => UnwrapParens(e) is
        IdentifierExpression or MemberReferenceExpression or IndexerExpression or ThisReferenceExpression;

    /// <summary>True when a copy-back assignment into this storage can be emitted: the
    /// target is assignable as far as its annotations prove, and re-evaluating its
    /// receiver/index parts for the assignment repeats no call or other side effect.</summary>
    private static bool CanCopyBackTo(Expression e) => UnwrapParens(e) switch
    {
        IdentifierExpression id => IsWritableMember(
            id.Annotation<MemberResolveResult>()?.Member ?? id.GetSymbol() as IMember),
        MemberReferenceExpression mr => IsWritableMember(
                mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember)
            && IsRepeatableTargetPart(mr.Target),
        IndexerExpression ix => IsWritableMember(
                ix.Annotation<MemberResolveResult>()?.Member ?? ix.GetSymbol() as IMember)
            && IsRepeatableTargetPart(ix.Target)
            && ix.Arguments.All(IsRepeatableTargetPart),
        _ => false,
    };

    private static bool IsWritableMember(IMember? member) => member switch
    {
        null => true,
        IProperty property => property.Setter is not null
            || property.ReturnType.Kind == TypeKind.ByReference,
        IField field => !field.IsReadOnly && !field.IsConst,
        _ => false,
    };

    private static bool IsRepeatableTargetPart(Expression? e) => UnwrapParens(e) switch
    {
        IdentifierExpression or ThisReferenceExpression or BaseReferenceExpression
            or TypeReferenceExpression or PrimitiveExpression or NullReferenceExpression => true,
        MemberReferenceExpression mr => IsRepeatableTargetPart(mr.Target),
        IndexerExpression ix => IsRepeatableTargetPart(ix.Target)
            && ix.Arguments.All(IsRepeatableTargetPart),
        CastExpression cast => IsRepeatableTargetPart(cast.Expression),
        BinaryOperatorExpression bin => IsRepeatableTargetPart(bin.Left)
            && IsRepeatableTargetPart(bin.Right),
        UnaryOperatorExpression unary => IsRepeatableTargetPart(unary.Expression),
        _ => false,
    };

    /// <summary>Bitwise-not on a floating-point operand (CS0023): native code negates the bit pattern held in the
    /// register, so reinterpret the bits as the same-width integer before negating.</summary>
    /// <summary>
    /// An iterator factory whose arguments the lifter routed into state-machine field stores —
    /// <c>x = recv.Factory(); … x.triggerHash = h;</c> — does not bind (CS7036). When every factory
    /// parameter is stored into the result before any other use, fold the stores back into the call.
    /// A parameter with no store folds as <c>default</c> only when the method's state machine
    /// provably has no capture field for it: an iterator parameter the body never reads is not
    /// captured, so its value cannot reach the body. A captured-but-unstored parameter declines.
    /// </summary>
    internal static void FoldIteratorFactoryStores(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = "";
        var usings = new List<UsingDeclaration>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is NamespaceDeclaration ns && enclosingNs.Length == 0) enclosingNs = ns.Name ?? "";
            else if (n is UsingDeclaration u) usings.Add(u);
        });
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i].Parent is null) continue;
                InvocationExpression? inv;
                string? targetKey;
                VariableDeclarationStatement? declStmt = null;
                if (stmts[i] is ExpressionStatement { Expression: AssignmentExpression { Right: InvocationExpression e1 } a1 }
                    && a1.Left is IdentifierExpression or MemberReferenceExpression)
                {
                    inv = e1;
                    targetKey = a1.Left.ToString();
                }
                else if (stmts[i] is VariableDeclarationStatement { Variables.Count: 1 } vds
                    && vds.Variables.Single().Initializer is InvocationExpression e2)
                {
                    inv = e2;
                    targetKey = vds.Variables.Single().Name;
                    declStmt = vds;
                }
                else continue;
                var annotated = (inv.Annotation<InvocationResolveResult>()?.Member
                    ?? inv.Target.Annotation<MemberResolveResult>()?.Member
                    ?? inv.Target.GetSymbol()) as IMethod;
                var candidates = annotated is not null ? [annotated] : ReceiverTypeCandidates(inv, compilation, enclosingNs, usings);
                if (candidates.Count == 0) continue;
                // Only an iterator factory has parameter-named state-machine fields to receive the
                // arguments the lifter left out of the call. An ordinary factory returning a user
                // type with a same-named member (`var s = Map.GetSetting(id); s.id = id;`) is not
                // this shape: folding there duplicates the argument and drops the real store.
                var resultType = inv.Annotation<ResolveResult>()?.Type;
                var declTypeName = declStmt?.Type switch
                {
                    SimpleType dst => dst.Identifier,
                    MemberType dmt => dmt.MemberName,
                    _ => null,
                };
                var iteratorCandidates = candidates.Where(m => IsIteratorFactoryType(m.ReturnType)).ToList();
                var declIsIterator = declTypeName is "IEnumerator" or "IEnumerable"
                    || (declTypeName is not null && IsStateMachineTypeName(declTypeName));
                if (iteratorCandidates.Count == 0 && !IsIteratorFactoryType(resultType) && !declIsIterator)
                    continue;
                if (iteratorCandidates.Count > 0) candidates = iteratorCandidates;
                if (declStmt is not null)
                {
                    // A factory result declared with the state machine's own type does not convert
                    // from the factory's IEnumerator return (CS0266); spell the declared type as
                    // the factory's return type.
                    var ret = candidates[0].ReturnType;
                    var declType = declStmt.Type.Annotation<TypeResolveResult>()?.Type;
                    var isMachineType = declType?.GetDefinition() is { } def
                        && def.DeclaringTypeDefinition is not null
                        && def.DeclaringTypeDefinition.Equals(candidates[0].DeclaringTypeDefinition)
                        && !def.Equals(ret.GetDefinition());
                    if (!isMachineType && declType is null && declStmt.Type.ToString().Contains("_d__"))
                        isMachineType = true;
                    if (isMachineType && ret is not null && !ret.Equals(declType))
                        declStmt.Type = new TypeSystemAstBuilder().ConvertType(ret);
                }
                if (inv.Arguments.Count != 0) continue;
                var paramNames = candidates.SelectMany(m => m.Parameters.Select(p => p.Name)).Distinct().ToList();
                if (paramNames.Count == 0) continue;
                var stores = new Dictionary<string, ExpressionStatement>();
                var argExprs = new Dictionary<string, Expression>();
                var invalid = false;
                for (var j = i + 1; j < stmts.Count; j++)
                {
                    var s = stmts[j];
                    if (IsNativeHousekeepingStatement(s)) continue;
                    if (s is ExpressionStatement { Expression: AssignmentExpression storeAssign }
                        && storeAssign.Left is MemberReferenceExpression { Target: { } storeTarget, MemberName: var fname }
                        && storeTarget.ToString() == targetKey && paramNames.Contains(fname)
                        && storeAssign.Operator == AssignmentOperatorType.Assign)
                    {
                        if (stores.ContainsKey(fname)) { invalid = true; break; }
                        stores[fname] = (ExpressionStatement)s;
                        argExprs[fname] = storeAssign.Right;
                        if (stores.Count == paramNames.Count) break;
                        continue;
                    }
                    // The first other use closes the store window: stores
                    // after it belong to the result's own life, not the
                    // factory call.
                    if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == targetKey
                            || n is MemberReferenceExpression mr && mr.Target.ToString() == targetKey))
                        break;
                }
                if (invalid) continue;
                var distinct = candidates
                    .GroupBy(m => m.FullName + "(" + string.Join(",", m.Parameters.Select(p => p.Type.FullName)) + ")")
                    .Select(g => g.First()).ToList();
                var exact = distinct.Where(m =>
                    m.Parameters.Count == stores.Count && m.Parameters.All(p => stores.ContainsKey(p.Name))).ToList();
                var method = exact.Count == 1 ? exact[0] : null;
                if (method is null && exact.Count == 0)
                {
                    var subset = distinct.Where(m =>
                        m.Parameters.Count > stores.Count
                        && stores.Keys.All(name => m.Parameters.Any(p => p.Name == name))
                        && m.Parameters.Where(p => !stores.ContainsKey(p.Name))
                            .All(p => IsUncapturedIteratorParameter(m, p))).ToList();
                    if (subset.Count == 1) method = subset[0];
                }
                if (method is null) continue;
                foreach (var parameter in method.Parameters)
                {
                    inv.Arguments.Add(argExprs.TryGetValue(parameter.Name, out var stored)
                        ? stored.Detach()
                        : new DefaultValueExpression(
                            new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(parameter.Type)));
                }
                foreach (var s in stores.Values) s.Remove();
            }
        }
    }

    /// <summary>True when <paramref name="parameter"/> of an iterator method is provably
    /// uncaptured: exactly one state-machine nested type belongs to the method and it has
    /// no field for the parameter. The compiler captures every parameter the iterator body
    /// reads, so no capture field means the value cannot reach the body and
    /// <c>default</c> is exact. By-reference, params and optional parameters decline:
    /// their call-site spelling is not a plain default.</summary>
    private static bool IsUncapturedIteratorParameter(IMethod method, IParameter parameter)
    {
        if (parameter.ReferenceKind != ReferenceKind.None || parameter.IsParams
            || parameter.IsOptional
            || parameter.Type.Kind is TypeKind.Unknown or TypeKind.ByReference)
            return false;
        var declaring = method.DeclaringTypeDefinition;
        if (declaring is null) return false;
        var machines = declaring.NestedTypes.Where(t => IsMachineTypeFor(t.Name, method.Name)).ToList();
        if (machines.Count != 1) return false;
        return !machines[0].GetFields().Any(f =>
            f.Name == parameter.Name
            || f.Name == "<>3__" + parameter.Name
            || f.Name.EndsWith("__" + parameter.Name, StringComparison.Ordinal));
    }

    private static bool IsMachineTypeFor(string typeName, string methodName)
    {
        var marker = typeName.IndexOf("d__", StringComparison.Ordinal);
        if (marker <= 0) return false;
        var suffix = typeName[(marker + 3)..];
        if (suffix.Length == 0 || !suffix.All(char.IsAsciiDigit)) return false;
        var prefix = typeName[..marker].Trim('_', '<', '>');
        return prefix == methodName;
    }

    private static bool TryWrapReadonlyRef(DirectionExpression dir, ICompilation? compilation)
    {
        if (UnwrapParens(dir.Expression) is InvocationExpression
            { Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asTarget,
              Arguments.Count: 1 } asCall
            && asCall.Arguments.Single() is DirectionExpression { FieldDirection: FieldDirection.Ref } inner
            && IsReadonlyRooted(inner.Expression, compilation))
        {
            var asRef = new MemberReferenceExpression(asTarget.Target.Clone(), "AsRef");
            asRef.TypeArguments.Add(asTarget.TypeArguments[0].Clone());
            var wrapped = new InvocationExpression(asRef,
                new DirectionExpression { FieldDirection = FieldDirection.In, Expression = inner.Expression.Detach() });
            inner.ReplaceWith(new DirectionExpression { FieldDirection = FieldDirection.Ref, Expression = wrapped });
            return true;
        }
        if (IsReadonlyRooted(dir.Expression, compilation)
            && dir.Expression is IdentifierExpression or MemberReferenceExpression)
        {
            var unsafeType = new MemberType(
                new MemberType(new MemberType(new SimpleType("System"), "Runtime"), "CompilerServices"), "Unsafe");
            var asRef = new MemberReferenceExpression(new TypeReferenceExpression(unsafeType), "AsRef");
            dir.Expression = new InvocationExpression(asRef,
                new DirectionExpression { FieldDirection = FieldDirection.In, Expression = dir.Expression.Detach() });
            return true;
        }
        return false;
    }
}
