using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;

using Il2CppStudio.Core.Decompilation.Transforms;
namespace Il2CppStudio.Core.Decompilation.Transforms.Casts;

/// <summary>
/// Recovers the cast that stands behind object-typed placeholders: a boxed delegate construction, an object-valued
/// assignment or return, a struct or enum value cast whose operand is another value type.
/// </summary>
internal static class CastFixups
{
    private static Expression UnwrapParens(Expression e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    /// <summary>
    /// A shared generic body records a delegate argument at an all-<c>object</c> instantiation of the same delegate
    /// type — <c>(Action&lt;object&gt;)(Action&lt;T&gt;)x</c> — because the native code specialised the type argument
    /// away. C# then infers the type parameter as <c>object</c>, which can violate the parameter's constraints
    /// (CS0311). Dropping the cast lets inference use the precise delegate type the operand already has.
    /// </summary>
    public static void StripObjectDelegateCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree).ToList())
        {
            if (cast.Parent is not InvocationExpression invocation) continue;
            if (invocation.Annotation<InvocationResolveResult>()?.Member is not IMethod method) continue;
            if (method.TypeParameters.Count == 0) continue;
            var index = invocation.Arguments.TakeWhile(a => a != cast).Count();
            if ((uint)index >= (uint)method.Parameters.Count) continue;
            var parameterType = method.Parameters[index].Type;
            if (parameterType is ByReferenceType byRef) parameterType = byRef.ElementType;
            if (parameterType is not ParameterizedType target || !AllObjectArguments(target)) continue;

            var operand = UnwrapParens(cast.Expression);
            var innerType = operand switch
            {
                CastExpression innerCast => innerCast.Type.Annotation<TypeResolveResult>()?.Type,
                ObjectCreateExpression create => create.Annotation<ResolveResult>()?.Type
                    ?? create.Type.Annotation<TypeResolveResult>()?.Type,
                _ => null,
            };
            if (innerType is null || innerType.Kind != TypeKind.Delegate) continue;
            if (AllObjectArguments(innerType)) continue;
            if (cast.Type.Annotation<TypeResolveResult>()?.Type is not { } outerCastType
                || !string.Equals(outerCastType.GetDefinition()?.FullName, target.GetDefinition()?.FullName, StringComparison.Ordinal)
                || !string.Equals(innerType.GetDefinition()?.FullName, target.GetDefinition()?.FullName, StringComparison.Ordinal))
                continue;

            cast.ReplaceWith(cast.Expression.Detach());
        }
    }

    /// <summary>
    /// <c>x = (object)value</c> where <c>x</c> is a class or interface: the boxing cast hides the very conversion the
    /// assignment needs, and assigning the value itself is the conversion the original code had.
    /// </summary>
    public static void StripObjectAssignmentCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is not PrimitiveType { Keyword: "object" }) continue;
            var node = (AstNode)cast;
            while (node.Parent is ParenthesizedExpression) node = node.Parent;
            if (node.Parent is not AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign || assign.Right != node)
                continue;
            // Whatever accepts the boxed object accepts the value itself: boxing is implicit at every such target.
            cast.ReplaceWith(cast.Expression.Detach());
        }
    }

    /// <summary>A store into <c>this</c> has no C# form (CS1604): the IL copies a value over its own <c>this</c>, and the
    /// fields it means are the ones the value already has.</summary>
    /// <summary>
    /// `null is T x` — a type test whose subject the lift lost, so it stands on the null literal. The pattern itself
    /// (`is T x`, CS8117 "value required, but found '<null>'") needs an expression, and a boxed null is exactly the
    /// subject semantics of the test: it is never of type T, and the designation stays definitely assigned as it was.
    /// </summary>
    public static void WrapNullPatternOperands(SyntaxTree tree)
    {
        foreach (var test in AstWalk.Collect<BinaryOperatorExpression>(tree, b => b.Operator == BinaryOperatorType.IsPattern))
        {
            if (test.Left is not NullReferenceExpression || test.Parent is null) continue;
            test.Left.ReplaceWith(new CastExpression(new PrimitiveType("object"), new NullReferenceExpression()));
        }
    }

    /// <summary>
    /// A cast of a value the lifter could not resolve — a raw-bits <c>NativeIntrinsics.Asm</c>/<c>Reinterpret</c> chain, or
    /// the <c>default(T).Member</c> placeholder written for a member no stub declares — has no conversion C# can prove:
    /// <c>(IEnumerable&lt;T&gt;)</c> of a value whose static type is unrelated fails (CS0030). Keep the native provenance
    /// and reinterpret instead, the same model the lifter uses for every other raw-bit move.
    /// </summary>
    public static void RetargetOpaqueCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || cast.Type is PrimitiveType { Keyword: "object" }) continue;
            // A pointer or void target cannot be a generic type argument, so those casts stay as they are.
            if (cast.Type is ComposedType { PointerRank: > 0 } or PrimitiveType { Keyword: "void" or "dynamic" }) continue;
            if (AstWalk.HasAny(cast.Type, static t => t is ComposedType { PointerRank: > 0 })) continue;
            // An integral cast of the raw long is provable by C# itself and already denotes the same bits.
            if (NativeEscapeSanitizer.IsIntegralPrimitive(cast.Type)
                && NativeEscapeSanitizer.IsAsmCall(UnwrapParens(cast.Expression), out _)) continue;
            if (!IsOpaqueLiftedValue(cast.Expression)) continue;
            cast.ReplaceWith(new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                    "Reinterpret", cast.Type.Clone()),
                cast.Expression.Detach()));
        }
    }

    /// <summary>
    /// An inlined collection constructor stores an erased <c>object[]</c> into a typed array field through a double
    /// cast — <c>(list)._items = (object[])(object)items;</c> — which does not convert (CS0029). The native store
    /// is a plain pointer write, so reinterpret the erased array as the field's array type instead.
    /// </summary>
    public static void RetargetArrayStoreCasts(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree).ToList())
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var left = UnwrapParens(assign.Left);
            if (left.Annotation<ResolveResult>()?.Type is not { } leftType || leftType.Kind != TypeKind.Array) continue;
            var right = UnwrapParens(assign.Right);
            if (right is not CastExpression outer) continue;
            var inner = UnwrapParens(outer.Expression);
            if (inner is not CastExpression innerCast || innerCast.Type is not PrimitiveType { Keyword: "object" }) continue;
            var operand = UnwrapParens(innerCast.Expression);
            if (operand.Annotation<ResolveResult>()?.Type is { } operandType && operandType.Equals(leftType))
            {
                assign.Right.ReplaceWith(operand.Detach());
                continue;
            }
            // The field annotation resolves against the erased shared spec (object[]); the
            // receiver variable's declared instantiation carries the real element type.
            AstType astType;
            var receiver = (left as MemberReferenceExpression) is { } leftMember
                ? UnwrapParens(leftMember.Target) as IdentifierExpression
                : null;
            var receiverType = receiver?.Annotation<ResolveResult>()?.Type
                ?? receiver?.Annotation<LocalResolveResult>()?.Type;
            if (receiverType is ParameterizedType pt && pt.TypeArguments.Count == 1
                && outer.Type.Clone() is ComposedType outerArray && outerArray.ArraySpecifiers.Count > 0)
            {
                outerArray.BaseType = new TypeSystemAstBuilder().ConvertType(pt.TypeArguments[0]);
                astType = outerArray;
            }
            else
                astType = new TypeSystemAstBuilder().ConvertType(leftType);
            assign.Right.ReplaceWith(new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                    "Reinterpret", astType),
                operand.Detach()));
        }
    }

    /// <summary>True for expressions built entirely from native fallbacks (see <see cref="RetargetOpaqueCasts"/>).</summary>
    private static bool IsOpaqueLiftedValue(Expression e, bool underMember = false)
    {
        e = UnwrapParens(e);
        switch (e)
        {
            case MemberReferenceExpression mr:
                return IsOpaqueLiftedValue(mr.Target, underMember: true);
            case DefaultValueExpression:
                return underMember;   // default(T).Member — the unresolvable-member placeholder, not a real default value
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "Reinterpret" } }:
                return true;
            default:
                return false;
        }
    }

    public static void RetargetInvalidValueCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Annotations.OfType<CallInstruction>().Any(call => call.Method is { IsOperator: true, Name: "op_Implicit" or "op_Explicit" }))
                continue;
            if (cast.Type is ComposedType or PrimitiveType) continue;
            var target = cast.Type.Annotation<TypeResolveResult>()?.Type;
            if (target is null || target.Kind is not (TypeKind.Struct or TypeKind.Enum)) continue;
            var source = UnwrapParens(cast.Expression).Annotation<ResolveResult>()?.Type;
            if (source is null || source.Kind is not (TypeKind.Struct or TypeKind.TypeParameter)) continue;
            if (target.Kind == TypeKind.Enum || source.Kind == TypeKind.Enum) continue;
            if (source.TypeArguments.Count > 0 || target.TypeArguments.Count > 0) continue;
            if (source.GetDefinition() is { } sourceDef && target.GetDefinition() is { } targetDef && sourceDef == targetDef) continue;
            var repl = new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                    "Reinterpret", cast.Type.Clone()), cast.Expression.Detach());
            cast.ReplaceWith(repl);
        }
    }

    /// <summary>
    /// <c>(SomeType)value</c> where <c>value</c> is typed by a generic parameter (CS0030: a type parameter converts only to
    /// <c>object</c> and to its constraints). The cast is what a runtime conversion would do, so it goes through
    /// <c>object</c>, which is legal for every type argument.
    /// </summary>
    public static void InsertObjectCastsFromTypeParameters(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || cast.Type is ComposedType) continue;
            // An outer cast to object already boxes; wrapping again only doubles it.
            if (cast.Type is PrimitiveType { Keyword: "object" }) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is CastExpression or ParenthesizedExpression) continue;
            if (operand.Annotation<ResolveResult>()?.Type is not { Kind: TypeKind.TypeParameter }) continue;
            var wrapped = new CastExpression((AstType)cast.Type.Clone(),
                new CastExpression(new PrimitiveType("object"), cast.Expression.Detach()));
            cast.ReplaceWith(wrapped);
        }
    }

    private static bool AllObjectArguments(IType type) =>
        type.TypeArguments.Count > 0 && type.TypeArguments.All(a => a.IsKnownType(KnownTypeCode.Object));
}
