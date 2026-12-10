using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A bare type name that only exists as a nested type of a sibling. The IL references the enum
/// <c>Event2D_Controller/CgEffectParam/Type</c> by its own name, so the emitted reference is
/// <c>Type.SX</c>; inside <c>Event2D_Controller</c> that name is not in scope (<c>System.Type</c> wins),
/// and the member access is CS0117. The type is qualified through the nesting chain that is actually in
/// scope (<c>CgEffectParam.Type.SX</c>).
///
/// Only rewritten when the name is not declared in any enclosing scope, the tree declares a nested type of
/// that name with the referenced member, and exactly one such declaration exists.
/// </summary>
public static class NestedTypeQualification
{
    public static void Apply(SyntaxTree tree)
    {
        var declarations = AstWalk.Collect<TypeDeclaration>(tree);
        if (declarations.Count == 0) return;

        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var name = member.Target switch
            {
                TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0 } simple } => simple.Identifier,
                IdentifierExpression identifier => identifier.Identifier,
                _ => null,
            };
            if (name is null || name.Length == 0 || !char.IsUpper(name[0])) continue;

            var scopes = new List<TypeDeclaration>();
            for (AstNode? node = member.Parent; node is not null; node = node.Parent)
                if (node is TypeDeclaration scope) scopes.Add(scope);
            if (scopes.Count == 0) continue;

            // A name that an enclosing (or enclosing-nested) type declares is already in scope.
            var inScope = scopes.Any(s => s.Name == name || s.Members.OfType<TypeDeclaration>().Any(t => t.Name == name));
            if (inScope) continue;

            // A bare identifier can also be a value that happens to be named like the type; only a type reference is
            // qualified. Locals, parameters and any member name shadow the nested type.
            if (member.Target is IdentifierExpression && IsValueName(member, scopes, name)) continue;

            TypeDeclaration? match = null;
            var count = 0;
            foreach (var candidate in declarations)
            {
                if (candidate.Name != name) continue;
                if (candidate.Parent is not TypeDeclaration) continue;
                if (!HasMember(candidate, member.MemberName)) continue;
                match = candidate;
                count++;
            }
            if (count != 1 || match is null) continue;

            var chain = new List<TypeDeclaration>();
            for (var d = match; d is not null; d = d.Parent as TypeDeclaration) chain.Add(d);

            // Anchor at the outermost type whose declaring type is in scope; that is the shortest chain that resolves.
            var start = -1;
            for (var k = chain.Count - 1; k >= 0; k--)
                if (chain[k].Parent is TypeDeclaration parent && scopes.Contains(parent))
                {
                    start = k;
                    break;
                }
            if (start < 0) continue;

            AstType type = new SimpleType(chain[start].Name);
            for (var k = start - 1; k >= 0; k--)
                type = new MemberType { Target = type, MemberName = chain[k].Name };

            member.Target = new TypeReferenceExpression(type);
        }
    }

    private static bool IsValueName(MemberReferenceExpression member, List<TypeDeclaration> scopes, string name)
    {
        foreach (var scope in scopes)
            foreach (var memberNode in scope.Members)
                if (memberNode is EntityDeclaration { Name: var memberName } && memberName == name)
                    return true;

        for (AstNode? node = member.Parent; node is not null; node = node.Parent)
        {
            switch (node)
            {
                case VariableInitializer v when v.Name == name:
                case ParameterDeclaration p when p.Name == name:
                    return true;
                case EntityDeclaration:
                    return false;
            }
        }
        return false;
    }

    private static bool HasMember(TypeDeclaration type, string name)
    {
        foreach (var member in type.Members)
            if (member is EntityDeclaration { Name: var memberName } && memberName == name)
                return true;
        return false;
    }
}
