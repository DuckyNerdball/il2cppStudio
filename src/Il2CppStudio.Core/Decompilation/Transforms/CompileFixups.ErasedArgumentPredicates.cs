using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    private static void UnwrapPrintedByRefArguments(InvocationExpression inv, IMethod defMethod,
        ICompilation? compilation, string enclosingNs)
    {
        if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: > 0 } printedMr) return;
        // A by-ref (`in T`) parameter instantiated with the caller's own type
        // parameter: subs inference skips type-parameter candidates, but the
        // printed explicit argument already pins the shape. An erased (object)
        // wrapper around a value of exactly that printed type is unwrapped
        // (CS1503 against `in T` otherwise).
        for (var i = 0; i < inv.Arguments.Count; i++)
        {
            if (defMethod.Parameters[i].Type is not ByReferenceType byRefParam
                || byRefParam.ElementType is not ITypeParameter elemParam
                || elemParam.Index >= printedMr.TypeArguments.Count) continue;
            var printedAst = printedMr.TypeArguments.ElementAt(elemParam.Index);
            var printedArgType = printedAst.Annotation<TypeResolveResult>()?.Type
                ?? TypeFromPrinted(printedAst, compilation, enclosingNs);
            var rawArg = inv.Arguments.ElementAt(i);
            var inner = rawArg is DirectionExpression dir ? dir.Expression : rawArg;
            if (UnwrapErasedWrapper(inner) is { } unwrappedInner
                && StaticTypeOfExpr(unwrappedInner) is { } innerType
                && (innerType.Equals(printedArgType)
                    || (innerType is ITypeParameter innerParam && innerParam.Name == elemParam.Name
                        && printedAst is SimpleType { Identifier: var printedId } && printedId == elemParam.Name)))
            {
                if (rawArg is DirectionExpression dir2) dir2.Expression.ReplaceWith(unwrappedInner.Detach());
                else rawArg.ReplaceWith(unwrappedInner.Detach());
            }
        }
    }

    private static bool IsPrintedObjectType(AstType? t) =>
        t is PrimitiveType { Keyword: "object" }
        || t?.ToString() is "object" or "System.Object";

    private static bool IsLeakedPlaceholderType(AstType? t) =>
        t is not null and not ComposedType && IsLeakedTypeName(t.ToString());

    private static bool CandidateMatchesKeyword(IType candidate, string keyword) => keyword switch
    {
        "int" => candidate.IsKnownType(KnownTypeCode.Int32),
        "long" => candidate.IsKnownType(KnownTypeCode.Int64),
        "uint" => candidate.IsKnownType(KnownTypeCode.UInt32),
        "ulong" => candidate.IsKnownType(KnownTypeCode.UInt64),
        "short" => candidate.IsKnownType(KnownTypeCode.Int16),
        "ushort" => candidate.IsKnownType(KnownTypeCode.UInt16),
        "byte" => candidate.IsKnownType(KnownTypeCode.Byte),
        "sbyte" => candidate.IsKnownType(KnownTypeCode.SByte),
        "bool" => candidate.IsKnownType(KnownTypeCode.Boolean),
        "char" => candidate.IsKnownType(KnownTypeCode.Char),
        "float" => candidate.IsKnownType(KnownTypeCode.Single),
        "double" => candidate.IsKnownType(KnownTypeCode.Double),
        "string" => candidate.IsKnownType(KnownTypeCode.String),
        "decimal" => candidate.IsKnownType(KnownTypeCode.Decimal),
        _ => true,
    };

    private static bool IsNullLiteralCast(Expression e) => UnwrapParens(e) switch
    {
        NullReferenceExpression => true,
        DefaultValueExpression => true,
        CastExpression cast => IsNullLiteralCast(cast.Expression),
        _ => false,
    };

    private static bool IsNullOrDefaultObject(Expression? e)
    {
        if (e is null) return true;
        return UnwrapParens(e) switch
        {
            NullReferenceExpression => true,
            DefaultValueExpression dv => IsPrintedObjectType(dv.Type)
                || dv.Type?.Annotation<TypeResolveResult>()?.Type?.IsKnownType(KnownTypeCode.Object) == true,
            CastExpression cast when IsPrintedObjectType(cast.Type) =>
                UnwrapParens(cast.Expression) is NullReferenceExpression or DefaultValueExpression,
            _ => false,
        };
    }

    private static bool IsOpaqueNativeSource(Expression e) => UnwrapParens(e) switch
    {
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } => true,
        CastExpression cast => IsOpaqueNativeSource(cast.Expression),
        _ => false,
    };

    private static Expression? UnwrapErasedWrapper(Expression e)
    {
        var u = UnwrapParens(e);
        if (u is CastExpression oc && IsPrintedObjectType(oc.Type))
            return UnwrapParens(oc.Expression);
        if (u is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw, Arguments.Count: 1 } ri
            && IsPrintedObjectType(rw.TypeArguments.First()))
            return UnwrapParens(ri.Arguments.Single());
        return null;
    }

    private static bool IsEnclosingTypeParameterCandidate(IType candidate, ITypeDefinition? enclosingDef)
    {
        if (enclosingDef is null) return false;
        if (candidate is ITypeParameter tp && tp.Owner is ITypeDefinition od && od.FullName == enclosingDef.FullName)
            return true;
        return candidate.TypeArguments.Any(a => IsEnclosingTypeParameterCandidate(a, enclosingDef));
    }

    private static IType SubstituteTypeParams(IType t, Dictionary<int, IType> subs)
    {
        switch (t)
        {
            case ITypeParameter tp2 when tp2.Owner is IMethod && subs.TryGetValue(tp2.Index, out var sub):
                return sub;
            case ParameterizedType pt when pt.GetDefinition() is { } def:
                var newArgs = pt.TypeArguments.Select(a => SubstituteTypeParams(a, subs)).ToList();
                return newArgs.SequenceEqual(pt.TypeArguments) ? t : new ParameterizedType(def, newArgs);
            default:
                return t;
        }
    }

    private static bool IsErasedDefault(Expression e) =>
        e is DefaultValueExpression dv && IsPrintedObjectType(dv.Type)
        || e is CastExpression { Expression: var castNull } cast && IsPrintedObjectType(cast.Type)
            && UnwrapParens(castNull) is NullReferenceExpression or DefaultValueExpression
        || e is InvocationExpression rie
            && rie.Target is MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rmt
            && IsPrintedObjectType(rmt.TypeArguments.First())
            && rie.Arguments.Count == 1
            && UnwrapParens(rie.Arguments.Single()) is NullReferenceExpression or DefaultValueExpression;

    private static string? DeclaredTypeText(InvocationExpression inv, string name) =>
        inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
            .FirstOrDefault(v => v.Variables.Any(x => x.Name == name))?.Type.ToString();

    private static AstType? GenericArgumentAst(AstType? t) => t switch
    {
        SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.FirstOrDefault()?.Clone(),
        MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.FirstOrDefault()?.Clone(),
        _ => null,
    };

    private static bool IsIntegral(IType? t) => t is not null && (t.IsKnownType(KnownTypeCode.SByte) || t.IsKnownType(KnownTypeCode.Byte)
        || t.IsKnownType(KnownTypeCode.Int16) || t.IsKnownType(KnownTypeCode.UInt16)
        || t.IsKnownType(KnownTypeCode.Int32) || t.IsKnownType(KnownTypeCode.UInt32)
        || t.IsKnownType(KnownTypeCode.Int64) || t.IsKnownType(KnownTypeCode.UInt64)
        || t.IsKnownType(KnownTypeCode.Char));
}
