using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Recovers interface calls the lifter could not type.
///
/// IL2CPP dispatches an interface call through the receiver's interface vtable slot, which the lifter cannot
/// name, so the body comes out as
/// <c>NativeIntrinsics.CallNative("indirect@RVA", Reinterpret&lt;long&gt;(recv), …)</c>. The decompiled AST still
/// knows the static type of <c>recv</c>, and for an interface that type's member list is short, so the call can
/// be named again: when the receiver is typed as an interface and exactly one instance method of that interface
/// accepts the argument list, the placeholder becomes a normal call (<c>logHandler.LogException(exception,
/// context)</c>), with get/set accessors rendered as property reads/writes.
///
/// Every rewrite is unique-match only: an interface with two methods of the same arity is left untouched, as is
/// a call whose arguments are not assignable to the candidate's parameters. Only statement-position calls with
/// a <c>void</c> target are rewritten, so the intrinsic's <c>long</c> result never has to be invented.
/// </summary>
public static class IndirectInterfaceCallRecovery
{
    public static void Apply(SyntaxTree tree)
    {
        List<InvocationExpression>? sites = null;
        AstWalk.Visit<InvocationExpression>(tree, inv =>
        {
            if (IsIndirectCallNative(inv)) (sites ??= []).Add(inv);
        });
        if (sites is null) return;
        foreach (var inv in sites)
            TryRewrite(inv);
    }

    private static readonly bool Debug = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_DEBUG_INDIRECT") == "1";

    private static bool IsIndirectCallNative(InvocationExpression inv) =>
        inv.Target is MemberReferenceExpression { MemberName: "CallNative" }
        && inv.Arguments.Count >= 2
        && inv.Arguments.First() is PrimitiveExpression { Value: string name }
        && name.StartsWith("indirect@", StringComparison.Ordinal);

    private static void TryRewrite(InvocationExpression inv)
    {
        // Statement position uses the call's side effect only. Value position is trusted just when the surrounding
        // intrinsic cast names exactly the method's return type - then the rewritten call keeps that static type and
        // nothing has to be converted (a `Reinterpret<long>` around a method returning `void`/`bool` is left alone).
        var target = (Expression)inv;
        IType? expectedReturn = null;
        if (inv.Parent is not ExpressionStatement)
        {
            if (!TryGetValueContext(inv, out var outer, out var outerType)) return;
            target = outer;
            expectedReturn = outerType;
        }

        var args = inv.Arguments.ToList();
        var receiver = Unwrap(args[1]);
        if (receiver is null || TypeOf(receiver) is not { Kind: TypeKind.Interface } receiverType)
        {
            if (Debug) Console.Error.WriteLine($"[iir] skip {inv.Arguments.First()}: receiver type {TypeOf(receiver!)?.FullName ?? "<null>"}");
            return;
        }

        // Drop the trailing dispatch/system-vector arguments the intrinsic carries (`Asm("*(LocalExpr + 0x8)")`,
        // or a literal 0 placeholder); whatever remains is the real argument list.
        var callArgs = new List<Expression>();
        for (var i = 2; i < args.Count; i++)
        {
            var inner = Unwrap(args[i]);
            if (inner is null) continue;
            callArgs.Add(inner);
        }
        while (callArgs.Count > 0 && IsPlaceholder(callArgs[^1]))
            callArgs.RemoveAt(callArgs.Count - 1);

        // Longest argument list first: a trailing real `null`/`0` argument is indistinguishable from a
        // placeholder, so fall back to shorter arities until exactly one candidate fits. A parameterless
        // dispatch is never recovered - the fit would be vacuous and would bind whatever the type happens to have.
        for (var count = Math.Min(callArgs.Count, 4); count >= 1; count--)
        {
            if (Debug) Console.Error.WriteLine($"[iir] site {inv.Arguments.First()} recv={receiverType.FullName} count={count}");
            var candidate = FindUnique(receiverType, callArgs, count);
            if (candidate is null) continue;
            if (Build(candidate, receiver, callArgs.GetRange(0, count), expectedReturn) is not { } replacement) continue;
            var stmt = inv.Parent as ExpressionStatement; // detaches on ReplaceWith
            target.ReplaceWith(replacement);
            DropDispatchLookup(stmt, receiver);
            return;
        }
    }

    /// <summary>
    /// IL2CPP computes the interface method-info for the slot right before the dispatch call
    /// (<c>x = sub_4365C0(receiver, 0, slot, …)</c>). That helper only produces the dispatch metadata the recovered
    /// call no longer needs, so the statement goes with it - only when it is a bare statement on the same receiver.
    /// </summary>
    private static void DropDispatchLookup(ExpressionStatement? stmt, Expression receiver)
    {
        if (stmt is null) return;
        if (stmt.PrevSibling is not ExpressionStatement { Expression: InvocationExpression lookup } lookupStmt) return;
        if (lookup.Target is not MemberReferenceExpression { MemberName: "CallNative" }) return;
        var args = lookup.Arguments.ToList();
        if (args.Count < 2 || args[0] is not PrimitiveExpression { Value: string name } || !name.StartsWith("sub_", StringComparison.Ordinal)) return;
        if (Unwrap(args[1]) is not { } lookupReceiver) return;
        if (lookupReceiver.ToString() != receiver.ToString()) return;
        lookupStmt.Remove();
    }

    /// <summary>The cast intrinsic whose argument is this call, plus the static type that cast gives it.</summary>
    private static bool TryGetValueContext(InvocationExpression inv, out InvocationExpression outer, out IType type)
    {
        outer = null!;
        type = null!;
        if (inv.Parent is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } p) return false;
        if (p.Arguments.Count != 1 || !ReferenceEquals(p.Arguments.FirstOrDefault(), inv)) return false;
        if (TypeOf(p) is not { } t || t.Kind != TypeKind.Struct && t.Kind != TypeKind.Class && t.Kind != TypeKind.Interface) return false;
        outer = p;
        type = t;
        return true;
    }

    private static Expression? Build(IMethod method, Expression receiver, List<Expression> args, IType? expectedReturn)
    {
        if (method.AccessorOwner is IProperty property)
        {
            if (property.Setter is { } setter && setter.Equals(method) && args.Count == 1 && expectedReturn is null)
                return new AssignmentExpression(new MemberReferenceExpression(receiver.Clone(), property.Name), args[0].Clone());
            if (property.Getter is { } getter && getter.Equals(method) && args.Count == 0 && ReturnFits(property.ReturnType, expectedReturn))
                return new MemberReferenceExpression(receiver.Clone(), property.Name);
            return null; // indexers and events: not worth guessing the syntax from a slot alone
        }
        if (method.AccessorOwner is IEvent) return null;
        if (!ReturnFits(method.ReturnType, expectedReturn)) return null;
        var call = new InvocationExpression(new MemberReferenceExpression(receiver.Clone(), method.Name));
        foreach (var a in args) call.Arguments.Add(a.Clone());
        return call;
    }

    /// <summary>Statement position needs <c>void</c>; value position needs the exact type the cast already declares.</summary>
    private static bool ReturnFits(IType returnType, IType? expectedReturn) => expectedReturn is null
        ? returnType.IsKnownType(KnownTypeCode.Void)
        : !returnType.IsKnownType(KnownTypeCode.Void) && returnType.FullName == expectedReturn.FullName;

    /// <summary>
    /// The single best-fitting non-generic instance method of <paramref name="type"/>: an exact parameter match
    /// beats an argument convertible through a base class/interface, which beats <c>object</c>. Anything with two
    /// equally good fits (an interface with both <c>Log(object)</c> and <c>set_LogHandler(ILogHandler)</c>) is left
    /// alone rather than guessed.
    /// </summary>
    private static IMethod? FindUnique(IType type, List<Expression> args, int count)
    {
        IMethod? found = null;
        var best = 0;
        var ties = 0;
        foreach (var m in CandidateMethods(type))
        {
            if (m.IsStatic || m.IsConstructor || m.TypeParameters.Count != 0) continue;
            var expanded = m.Parameters.Count == count + 1 && m.Parameters[^1].IsParams;
            if (m.Parameters.Count != count && !expanded) continue;
            if (m.Parameters.Any(p => p.IsParams) && !expanded) continue;
            if (m.Accessibility != Accessibility.Public) continue;
            var fit = 0;
            for (var i = 0; i < count; i++)
            {
                var s = Score(m.Parameters[i], TypeOf(args[i]));
                if (s == 0) { fit = 0; break; }
                fit = fit == 0 ? s : Math.Min(fit, s);
            }
            if (fit == 0) continue;
            if (Debug) Console.Error.WriteLine($"[iir]   candidate {m.Name}/{m.Parameters.Count} fit={fit}");
            if (fit > best) { best = fit; found = m; ties = 1; }
            else if (fit == best) ties++;
        }
        return ties == 1 ? found : null;
    }

    /// <summary>Interface and class members, including property accessors (which <c>GetMembers</c> reports as properties).</summary>
    private static IEnumerable<IMethod> CandidateMethods(IType type)
    {
        var seen = new HashSet<IMethod>();
        foreach (var member in type.GetMembers())
        {
            switch (member)
            {
                case IMethod m when seen.Add(m):
                    yield return m;
                    break;
                case IProperty p:
                    if (p.Getter is { } g && seen.Add(g)) yield return g;
                    if (p.Setter is { } s && seen.Add(s)) yield return s;
                    break;
            }
        }
    }

    private static int Score(IParameter parameter, IType? argument)
    {
        if (argument is null) return 0;
        if (parameter.Type.Kind == TypeKind.TypeParameter) return 0;
        if (parameter.Type.FullName == argument.FullName) return 3;
        if (parameter.Type.IsKnownType(KnownTypeCode.Object)) return 1; // weakest fit - a derived candidate must win
        return parameter.Type.Kind is TypeKind.Class or TypeKind.Interface && Derives(argument, parameter.Type) ? 2 : 0;
    }

    /// <summary>Reference conversion: walks base classes and implemented interfaces (a class may be walked to many types).</summary>
    private static bool Derives(IType from, IType target)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var stack = new Stack<IType>();
        stack.Push(from);
        while (stack.Count > 0)
        {
            var cur = stack.Pop();
            if (cur.Equals(target)) return true;
            if (!seen.Add(cur.FullName)) continue;
            foreach (var b in cur.DirectBaseTypes) stack.Push(b);
        }
        return false;
    }

    private static bool IsPlaceholder(Expression e) =>
        e is PrimitiveExpression { Value: 0 or 0L or null } ||
        (e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" } });

    /// <summary>Strips the <c>NativeIntrinsics.Reinterpret&lt;long&gt;(x)</c> wrappers the intrinsic call carries.</summary>
    private static Expression? Unwrap(Expression e)
    {
        while (true)
        {
            if (e is CastExpression cast) { e = cast.Expression; continue; }
            if (e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } inv && inv.Arguments.Count == 1)
            {
                e = inv.Arguments.First();
                continue;
            }
            return e;
        }
    }

    private static IType? TypeOf(Expression e) =>
        e.Annotation<ResolveResult>()?.Type
        ?? (e as MemberReferenceExpression)?.Annotation<MemberResolveResult>()?.Type
        ?? (e as IdentifierExpression)?.Annotation<ResolveResult>()?.Type
        ?? (e.GetSymbol() as IMethod)?.ReturnType;
}
