using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

namespace Il2CppStudio.Tests;

public sealed class ExplicitMemberNamesTests
{
    [Fact]
    public void GlobalNamespaceInterfaceQualifiesAsDoubleColonMemberChain()
    {
        var type = ExplicitMemberNames.QualifiedType("IHighlightable");

        Assert.IsType<MemberType>(type);
        Assert.Equal("global::IHighlightable", type.ToString());
        Assert.True(ExplicitMemberNames.SameType(type, "IHighlightable"));
    }

    [Fact]
    public void DottedInterfaceQualifiesAsMemberChain()
    {
        var type = ExplicitMemberNames.QualifiedType("System.Collections.IDictionary");

        Assert.Equal("global::System.Collections.IDictionary", type.ToString());
        Assert.True(ExplicitMemberNames.SameType(type, "System.Collections.IDictionary"));
        Assert.True(ExplicitMemberNames.SameType(new SimpleType("global::System.Collections.IDictionary"), "System.Collections.IDictionary"));
    }

    [Fact]
    public void AlreadyQualifiedAndGenericNamesKeepTextForm()
    {
        Assert.Equal("global::IHighlightable", ExplicitMemberNames.QualifiedType("global::IHighlightable").ToString());

        var generic = ExplicitMemberNames.QualifiedType("System.Collections.Generic.IEnumerator<System.Object>");
        var simple = Assert.IsType<SimpleType>(generic);
        Assert.Equal("global::System.Collections.Generic.IEnumerator<System.Object>", simple.Identifier);
    }
}
