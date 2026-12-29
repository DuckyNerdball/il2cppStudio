using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    private static IType? OperandStaticType(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        var t = StaticTypeOfExpr(UnwrapParens(operand));
        if (t is not null && t.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)
            && !t.IsKnownType(KnownTypeCode.Object)) return t;
        if (UnwrapParens(operand) is IdentifierExpression oid)
        {
            // Erased shared code annotates the local with a dummy type
            // parameter; its declaration in this method carries the type.
            var decl = inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                .FirstOrDefault(v => v.Variables.Any(x => x.Name == oid.Identifier));
            var dt = decl?.Type.Annotation<TypeResolveResult>()?.Type;
            if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
            dt = decl is not null ? TypeFromPrinted(decl.Type, compilation, enclosingNs) : null;
            if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
        }
        return t;
    }

    private static bool OperandIsIntegral(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        if (UnwrapParens(operand) is PrimitiveExpression lit
            && lit.Value is sbyte or byte or short or ushort or int or uint or long or ulong or char) return true;
        var t = OperandStaticType(inv, operand, compilation, enclosingNs);
        return t is not null && IsIntegral(t);
    }

    // Only a numeric (or enum) operand converts to an integral element
    // type: a whole struct boxed through object has no such conversion,
    // and casting it spells CS0030 where the erased form was CS1503.
    private static bool OperandCastableToIntegral(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        if (OperandIsIntegral(inv, operand, compilation, enclosingNs)) return true;
        var t = OperandStaticType(inv, operand, compilation, enclosingNs);
        if (t is null || t.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return true;
        if (t.IsKnownType(KnownTypeCode.Object)) return true;
        if (t.Kind == TypeKind.Enum) return true;
        return t.IsKnownType(KnownTypeCode.Single) || t.IsKnownType(KnownTypeCode.Double)
            || t.IsKnownType(KnownTypeCode.Decimal);
    }

    private static Expression CastToElementType(InvocationExpression inv, AstType elemAst, IType? elemType,
        Expression operandClone, Expression operandSource, ICompilation? compilation, string enclosingNs)
    {
        // An integral operand has no explicit conversion to bool (`(bool)1`
        // is CS0030); its boolean spelling is the `!= 0` test.
        if ((elemType?.IsKnownType(KnownTypeCode.Boolean) == true
                || elemAst is PrimitiveType { Keyword: "bool" })
            && OperandIsIntegral(inv, operandSource, compilation, enclosingNs))
            return new BinaryOperatorExpression(operandClone, BinaryOperatorType.InEquality, new PrimitiveExpression(0));
        return new CastExpression(elemAst, operandClone);
    }

    private static void TryRetargetOutLocal(InvocationExpression callInv, IMethod resolvedMethod, NamedArgumentExpression? namedArg,
        IdentifierExpression outId, int argIndex, ICompilation? comp, string ns, IReadOnlyList<UsingDeclaration> callUsings)
    {
        var paramIndex = argIndex;
        if (namedArg is not null && !string.IsNullOrEmpty(namedArg.Name))
        {
            var byName = resolvedMethod.Parameters.Select((p, idx) => (p, idx))
                .FirstOrDefault(x => x.p.Name == namedArg.Name);
            if (byName.p is null) return;
            paramIndex = byName.idx;
        }
        if (paramIndex >= resolvedMethod.Parameters.Count) return;
        var paramType = resolvedMethod.Parameters[paramIndex].Type;
        var elemType = paramType is ByReferenceType byRef ? byRef.ElementType : paramType;
        if (elemType is ITypeParameter tp && resolvedMethod.DeclaringType?.GetDefinition() is { } declaringDef)
        {
            var receiverType = ReceiverTypeOf(callInv, comp, ns, callUsings);
            if (receiverType is ParameterizedType pt && pt.GetDefinition() is { } ptDef
                && ptDef.Equals(declaringDef) && tp.Index < pt.TypeArguments.Count)
                elemType = pt.TypeArguments[tp.Index];
        }
        if (elemType.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return;
        var methodDecl = callInv.GetParent<MethodDeclaration>();
        if (methodDecl is null || methodDecl.Body is null) return;
        var declarations = methodDecl.Body.Descendants.OfType<VariableDeclarationStatement>()
            .Where(v => v.Variables.Count == 1 && v.Variables.Single().Name == outId.Identifier).ToList();
        if (declarations.Count != 1) return;
        var declaration = declarations[0];
        var variable = declaration.Variables.Single();
        if (!IsNullOrDefaultObject(variable.Initializer)) return;
        var declaredType = TypeFromPrinted(declaration.Type, comp, ns);
        if (!(declaration.Type is PrimitiveType { Keyword: "object" }
            || declaration.Type.ToString() is "object" or "System.Object"
            || declaredType?.IsKnownType(KnownTypeCode.Object) == true))
            return;
        var dirUses = methodDecl.Body.Descendants.OfType<DirectionExpression>()
            .Count(d => d.Expression is IdentifierExpression id && id.Identifier == outId.Identifier);
        if (dirUses != 1) return;
        if (methodDecl.Body.Descendants.OfType<AssignmentExpression>()
            .Any(a => a.Left is IdentifierExpression id && id.Identifier == outId.Identifier)) return;
        var newTypeAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(elemType);
        declaration.Type = newTypeAst;
        variable.Initializer = new DefaultValueExpression(newTypeAst.Clone());
    }

    private static IType? FieldTypeInContainingType(InvocationExpression inv, string fieldName,
        ICompilation? compilation, string enclosingNs)
    {
        var enclosingType = inv.GetParent<TypeDeclaration>();
        if (enclosingType is null) return null;
        foreach (var fieldDecl in enclosingType.Members.OfType<FieldDeclaration>())
        {
            foreach (var variable in fieldDecl.Variables)
            {
                if (variable.Name != fieldName) continue;
                var resolved = fieldDecl.ReturnType.Annotation<TypeResolveResult>()?.Type
                    ?? TypeFromPrinted(fieldDecl.ReturnType, compilation, enclosingNs);
                if (resolved is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return resolved;
            }
        }
        return null;
    }

    private static IType? ExpressionType(InvocationExpression inv, Expression expression,
        ICompilation? compilation, string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        var direct = StaticTypeOfExpr(expression);
        if (direct is not null) return direct;
        switch (UnwrapParens(expression))
        {
            case CastExpression cast:
                var castCore = (cast.Type as ComposedType)?.BaseType ?? cast.Type;
                var castType = castCore.Annotation<TypeResolveResult>()?.Type
                    ?? TypeFromPrinted(castCore, compilation, enclosingNs);
                if (castType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return castType;
                return ExpressionType(inv, cast.Expression, compilation, enclosingNs, usings);
            case IdentifierExpression id:
                var local = InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier);
                if (local.Type is not null)
                {
                    var localType = local.Type.Annotation<TypeResolveResult>()?.Type
                        ?? TypeFromPrinted(local.Type, compilation, enclosingNs);
                    if (localType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return localType;
                }
                return FieldTypeInContainingType(inv, id.Identifier, compilation, enclosingNs);
            case MemberReferenceExpression mr:
                IType? baseType = ReceiverExprType(UnwrapParens(mr.Target), mr, compilation, enclosingNs, usings);
                if (baseType is null && mr.Target is IdentifierExpression targetId)
                {
                    baseType = FieldTypeInContainingType(inv, targetId.Identifier, compilation, enclosingNs)
                        ?? TypeFromPrinted(new SimpleType(targetId.Identifier), compilation, enclosingNs);
                }
                if (baseType is not null)
                {
                    var lookupType = StripPointerAndRef(baseType);
                    var member = lookupType.GetMembers(m => m.Name == mr.MemberName)
                        .FirstOrDefault(m => m is IField or IProperty);
                    if (member is IField field) return SubstituteDeclaringTypeArguments(field.ReturnType, baseType);
                    if (member is IProperty property) return SubstituteDeclaringTypeArguments(property.ReturnType, baseType);
                }
                return null;
            case InvocationExpression iv:
                var candidates = ReceiverTypeCandidates(iv, compilation, enclosingNs, usings);
                if (candidates.Count == 1) return candidates[0].ReturnType;
                var symbol = (iv.Target.GetSymbol() as IMethod)
                    ?? (iv.Annotation<InvocationResolveResult>()?.Member as IMethod);
                return symbol?.ReturnType;
        }
        return null;
    }

    private static AstType? ReceiverElementAst(InvocationExpression inv, ICompilation? compilation,
        string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        var printed = inv.Target switch
        {
            MemberReferenceExpression mrt when UnwrapParens(mrt.Target) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reMrt }
                => GenericArgumentAst(reMrt.TypeArguments.FirstOrDefault()),
            MemberReferenceExpression mrtAs when UnwrapParens(mrtAs.Target) is InvocationExpression asInv
                && asInv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMrt
                => GenericArgumentAst(SharedGenericRecovery.AlignUnsafeAsTypeArguments(asInv, compilation, enclosingNs) ?? asMrt.TypeArguments.ElementAt(1)),
            PointerReferenceExpression prt when UnwrapParens(prt.Target) is CastExpression cast
                => GenericArgumentAst((cast.Type as ComposedType)?.BaseType ?? cast.Type),
            _ => null,
        };
        if (printed is not null) return printed;
        var recvType = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
        if (recvType is null) return null;
        recvType = StripPointerAndRef(recvType);
        if (recvType is ParameterizedType pt && pt.TypeArguments.Count > 0
            && pt.TypeArguments.All(a => a.Equals(pt.TypeArguments[0])))
            return new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(pt.TypeArguments[0]);
        return null;
    }

    private static bool SameLayout(IType a, IType b, Il2CppStudio.Core.Metadata.MetadataModel? model)
    {
        if (a.Kind != TypeKind.Struct || b.Kind != TypeKind.Struct
            || a.TypeArguments.Count != 0 || b.TypeArguments.Count != 0) return false;
        if (a.GetDefinition() is { } da && b.GetDefinition() is { } db)
        {
            if (da.KnownTypeCode != KnownTypeCode.None || db.KnownTypeCode != KnownTypeCode.None) return false;
            var fa = da.Fields.Where(f => !f.IsStatic).ToList();
            var fb = db.Fields.Where(f => !f.IsStatic).ToList();
            if (fa.Count > 0 && fb.Count > 0)
            {
                // Byte-layout prefix: the destination's primitive leaves must match the
                // source's first leaves (field names are irrelevant to a bit copy).
                var la = LeafTypes(da);
                var lb = LeafTypes(db);
                return la.Count > 0 && la.Count <= lb.Count && la.SequenceEqual(lb.Take(la.Count));
            }
        }
        if (model is null) return false;
        var ta = model.Types.FirstOrDefault(t => t.FullName == a.FullName);
        var tb = model.Types.FirstOrDefault(t => t.FullName == b.FullName);
        if (ta is null || tb is null || ta.Fields.Count == 0 || ta.Fields.Count > tb.Fields.Count) return false;
        return ta.Fields.Zip(tb.Fields).All(p =>
            p.First.Name == p.Second.Name
            && ModelTypeName(model, p.First.TypeIndex) == ModelTypeName(model, p.Second.TypeIndex));

        static string? ModelTypeName(Il2CppStudio.Core.Metadata.MetadataModel m, int idx) =>
            (uint)idx < (uint)m.Types.Count ? m.Types[idx].FullName : null;
    }
}
