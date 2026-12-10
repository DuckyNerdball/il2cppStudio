using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>
/// The two call-site repairs that took the assembly from 103 to 87 unique errors: a stale argument label that names
/// nothing, and a <c>ref</c> literal where C# needs an assignable variable. Each test also pins the near miss, because
/// both repairs are only correct when the shape proves it.
/// </summary>
public sealed class CompileFixupTests
{
    [Fact]
    public void DropsTheOnlyStaleLabel()
    {
        // The declaration lost the parameter but the IL still passed the argument by name.
        var tree = Tree(new ExpressionStatement(Invoke("SetConsumeActive", Named("value", new PrimitiveExpression(1)))));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        var output = Render(tree);
        Assert.Contains("Helper.SetConsumeActive(1);", output);
        Assert.DoesNotContain("value:", output);
    }

    [Fact]
    public void DropsLabelThatNamesTheParameterAPositionalArgumentAlreadyFilled()
    {
        // `AssignLocal(SymbolRef symref, DynValue value)` called as `AssignLocal(get(), symref: x)` — CS1744.
        var tree = Tree(new ExpressionStatement(Invoke("AssignLocal",
            Invoke("GetStoreValue", new IdentifierExpression("i")), Named("symref", new IdentifierExpression("x")))));
        var assignLocal = new MethodDeclaration
        {
            Name = "AssignLocal",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement(),
        };
        assignLocal.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("SymbolRef"), Name = "symref" });
        assignLocal.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("DynValue"), Name = "value" });
        ((TypeDeclaration)tree.Members.First()).Members.Add(assignLocal);

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        var output = Render(tree);
        Assert.DoesNotContain("symref:", output);
    }

    [Fact]
    public void KeepsLabelBehindAnotherNamedArgument()
    {
        // Dropping `value:` here would shift it onto the parameter that `index` already fills (CS8323).
        var tree = Tree(new ExpressionStatement(Invoke("SetConsumeActive",
            Named("index", new PrimitiveExpression(1)), Named("value", new PrimitiveExpression(2)))));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Contains("value: 2", Render(tree));
    }

    [Fact]
    public void MaterializesRefLiteralInsideElseIf()
    {
        // `else if (F(ref 0f))`: the temp has to be declared before the whole `if`, not inside the else branch.
        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0f)));
        var tree = Tree(new IfElseStatement
        {
            Condition = new IdentifierExpression("ready"),
            TrueStatement = new BlockStatement(),
            FalseStatement = new IfElseStatement { Condition = call, TrueStatement = new BlockStatement() },
        });

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.DoesNotContain("ref 0f", output);
        Assert.Contains("ref ", output);
        Assert.Contains("= 0f;", output);
    }

    [Fact]
    public void LeavesAssignableRefArgumentAlone()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("float"), "value", new PrimitiveExpression(0f)),
            new ExpressionStatement(Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("value")))));

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.Contains("TryParse(ref value)", output);
        Assert.DoesNotContain("= 0f;\n\t\tfloat", output);
    }

    private static InvocationExpression Invoke(string name, params Expression[] arguments)
    {
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), name));
        foreach (var argument in arguments) call.Arguments.Add(argument);
        return call;
    }

    private static NamedArgumentExpression Named(string name, Expression value) => new(name, value);

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = body,
        });
        var tree = new SyntaxTree();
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
