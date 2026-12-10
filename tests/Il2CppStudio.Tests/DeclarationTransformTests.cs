using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>
/// The declaration-side passes. Each needs two facts to agree before it rewrites a declaration, so the tests pin both
/// the shape that fires (checked against the Mono oracle while it was written) and the near miss that must stay put —
/// a pass that widens or qualifies on one signal alone is worse than the error it removes.
/// </summary>
public sealed class DeclarationTransformTests
{
    [Fact]
    public void NarrowsLocalWithCastStoreAndNarrowerSlot()
    {
        // Mono: `Mob mob = getMob(uid) as Mob;` — the slot `Mob mob2 = mob;` is the second, independent signal.
        var tree = Tree(
            Declare("CharacterBase", "mob", Call("Spawn")),
            Assign("mob", new CastExpression(new SimpleType("Mob"), new IdentifierExpression("characterBase"))),
            Declare("Mob", "mob2", new IdentifierExpression("mob")));

        LocalTypeNarrowing.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Mob mob = ", output);
        Assert.Contains("Mob mob2 = mob;", output);
    }

    [Fact]
    public void KeepsWideLocalWithoutNarrowerSlot()
    {
        // A single cast store is not enough: it may be a genuine conversion at one site.
        var tree = Tree(
            Declare("CharacterBase", "mob", Call("Spawn")),
            Assign("mob", new CastExpression(new SimpleType("Mob"), new IdentifierExpression("characterBase"))));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("CharacterBase mob = ", Render(tree));
    }

    [Fact]
    public void WidensStateMachineLocalToEnumerator()
    {
        // Mono: `IEnumerator routine = OpenDungeonResultUI(…);` — the slot holds the interface, not the machine.
        var tree = Tree(
            Declare("_OpenUI_d__12", "routine", null),
            Assign("routine", Call("OpenUI")));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("IEnumerator routine", Render(tree));
    }

    [Fact]
    public void KeepsStateMachineLocalUsedAsReceiver()
    {
        // `routine.MoveNext()` needs the machine type itself; widening would be CS1061 at the call.
        var tree = Tree(
            Declare("_OpenUI_d__12", "routine", null),
            Assign("routine", Call("OpenUI")),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("routine"), "MoveNext"))));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("_OpenUI_d__12 routine", Render(tree));
    }

    [Fact]
    public void QualifiesNestedTypeThroughItsDeclaringType()
    {
        // Mono names `Event2D_Controller/CgEffectParam/Type`; `Type.SX` alone binds to System.Type (CS0117).
        var outer = new TypeDeclaration { Name = "Event2D_Controller", ClassType = ClassType.Class };
        var holder = new TypeDeclaration { Name = "CgEffectParam", ClassType = ClassType.Class };
        var nested = new TypeDeclaration { Name = "Type", ClassType = ClassType.Enum };
        nested.Members.Add(new EnumMemberDeclaration { Name = "SX" });
        holder.Members.Add(nested);
        outer.Members.Add(holder);
        outer.Members.Add(Method("Use", Statement(EnumMember("Type", "SX"))));

        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        NestedTypeQualification.Apply(tree);

        Assert.Contains("CgEffectParam.Type.SX", Render(tree));
    }

    [Fact]
    public void KeepsNestedNameThatIsAlreadyInScope()
    {
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        var nested = new TypeDeclaration { Name = "Type", ClassType = ClassType.Enum };
        nested.Members.Add(new EnumMemberDeclaration { Name = "SX" });
        subject.Members.Add(nested);
        subject.Members.Add(Method("Use", Statement(EnumMember("Type", "SX"))));

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        NestedTypeQualification.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Type.SX;", output);
        Assert.DoesNotContain("Subject.Type", output);
    }

    [Fact]
    public void MakesNestedTypeOfExposedSignaturePublic()
    {
        // A `public` member naming a `private` nested type is CS0050/CS0052.
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        subject.Members.Add(new TypeDeclaration
        {
            Name = "Helper",
            ClassType = ClassType.Class,
            Modifiers = Modifiers.Private,
        });
        var getter = Method("Get", new ReturnStatement(new NullReferenceExpression()));
        getter.ReturnType = new SimpleType("Helper");
        getter.Modifiers = Modifiers.Public;
        subject.Members.Add(getter);

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        SignatureAccessibility.Apply(tree);

        Assert.Contains("public class Helper", Render(tree));
    }

    [Fact]
    public void KeepsNestedTypePrivateForPrivateMember()
    {
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        subject.Members.Add(new TypeDeclaration
        {
            Name = "Helper",
            ClassType = ClassType.Class,
            Modifiers = Modifiers.Private,
        });
        var getter = Method("Get", new ReturnStatement(new NullReferenceExpression()));
        getter.ReturnType = new SimpleType("Helper");
        subject.Members.Add(getter);

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        SignatureAccessibility.Apply(tree);

        Assert.Contains("private class Helper", Render(tree));
    }

    private static VariableDeclarationStatement Declare(string type, string name, Expression? initializer) => new()
    {
        Type = new SimpleType(type),
        Variables = { new VariableInitializer(name, initializer) },
    };

    private static ExpressionStatement Assign(string name, Expression value) =>
        new(new AssignmentExpression(new IdentifierExpression(name), value));

    private static InvocationExpression Call(string name) => new(new IdentifierExpression(name));

    private static ExpressionStatement Statement(Expression expression) => new(expression);

    /// <summary>`Type.SX` — the bare nested-name reference the lift emits.</summary>
    private static Expression EnumMember(string type, string member) =>
        new MemberReferenceExpression(new IdentifierExpression(type), member);

    private static MethodDeclaration Method(string name, params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        return new MethodDeclaration
        {
            Name = name,
            ReturnType = new PrimitiveType("void"),
            Body = body,
        };
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var tree = new SyntaxTree();
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(Method("Run", statements));
        tree.Members.Add(type);
        return tree;
    }

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }
}
