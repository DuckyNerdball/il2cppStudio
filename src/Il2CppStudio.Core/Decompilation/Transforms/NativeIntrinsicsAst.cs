using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Single construction point for references to the stub type <c>Il2CppStudio.Native.NativeIntrinsics</c>.
/// Transforms emit <c>Reinterpret&lt;T&gt;</c>, <c>AsRef&lt;T&gt;</c>, <c>AsPointer&lt;T&gt;</c>,
/// <c>CallNative</c> and <c>Asm</c> through these helpers so the emitted qualification and member
/// spelling are defined once.
/// </summary>
internal static class NativeIntrinsicsAst
{
    public static TypeReferenceExpression TypeReference() =>
        new(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics"));

    public static MemberReferenceExpression Member(string name, AstType? typeArgument = null)
    {
        var member = new MemberReferenceExpression(TypeReference(), name);
        if (typeArgument is not null) member.TypeArguments.Add(typeArgument);
        return member;
    }

    public static MemberReferenceExpression ReinterpretReference(AstType targetType) =>
        Member("Reinterpret", targetType);

    public static InvocationExpression Reinterpret(AstType targetType, Expression argument) =>
        new(ReinterpretReference(targetType), argument);

    public static MemberReferenceExpression AsRefReference(AstType targetType) =>
        Member("AsRef", targetType);

    public static InvocationExpression AsRef(AstType targetType, Expression argument) =>
        new(AsRefReference(targetType), argument);

    public static MemberReferenceExpression AsPointerReference(AstType targetType) =>
        Member("AsPointer", targetType);

    public static InvocationExpression AsPointer(AstType targetType, Expression argument) =>
        new(AsPointerReference(targetType), argument);
}
