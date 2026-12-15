using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

public sealed class ForeachRestorerTests
{
    [Fact]
    public void RestoresDecomposedArrayEnumeratorInDoWhileWithCollectionsUsing()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: true,
            new VariableDeclarationStatement(
                ArrayEnumeratorType(),
                "arrayEnumerator",
                new ObjectCreateExpression(ArrayEnumeratorType(), new CastExpression(new SimpleType("Array"), new NullReferenceExpression()))),
            AssignField("arrayEnumerator", "_array", new IdentifierExpression("enumValues")),
            AssignField("arrayEnumerator", "_index", new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression(1))),
            AssignField("arrayEnumerator", "_endIndex", new MemberReferenceExpression(new IdentifierExpression("enumValues"), "Length")),
            new IfElseStatement(
                MoveNextCall("arrayEnumerator"),
                new BlockStatement
                {
                    new DoWhileStatement
                    {
                        EmbeddedStatement = new BlockStatement(),
                        Condition = MoveNextCall("arrayEnumerator"),
                    },
                }),
            new IfElseStatement(
                new IsExpression(new IdentifierExpression("arrayEnumerator"), new SimpleType("IDisposable")),
                new BlockStatement()));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("IEnumerator arrayEnumerator = enumValues.GetEnumerator();", output);
        Assert.DoesNotContain("ArrayEnumerator", output);
        Assert.DoesNotContain("_array", output);
        Assert.DoesNotContain("_index", output);
        Assert.DoesNotContain("_endIndex", output);
    }

    [Fact]
    public void QualifiesIEnumeratorWhenCollectionsUsingIsAbsent()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: false,
            new VariableDeclarationStatement(
                ArrayEnumeratorType(),
                "e",
                new ObjectCreateExpression(ArrayEnumeratorType(), new NullReferenceExpression())),
            AssignField("e", "_index", new PrimitiveExpression(-1)),
            AssignField("e", "_array", new IdentifierExpression("items")),
            AssignField("e", "_endIndex", new MemberReferenceExpression(new IdentifierExpression("items"), "Length")));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("global::System.Collections.IEnumerator e = items.GetEnumerator();", output);
        Assert.DoesNotContain("_array", output);
    }

    [Fact]
    public void LeavesArrayEnumeratorAloneWhenEndIndexUsesDifferentArray()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: true,
            new VariableDeclarationStatement(
                ArrayEnumeratorType(),
                "e",
                new ObjectCreateExpression(ArrayEnumeratorType(), new NullReferenceExpression())),
            AssignField("e", "_array", new IdentifierExpression("a")),
            AssignField("e", "_index", new PrimitiveExpression(-1)),
            AssignField("e", "_endIndex", new MemberReferenceExpression(new IdentifierExpression("b"), "Length")));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Array.ArrayEnumerator e =", output);
        Assert.Contains("e._array = a;", output);
    }

    [Fact]
    public void LeavesArrayEnumeratorAloneWhenPrivateFieldIsReadLater()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: true,
            new VariableDeclarationStatement(
                ArrayEnumeratorType(),
                "e",
                new ObjectCreateExpression(ArrayEnumeratorType(), new NullReferenceExpression())),
            AssignField("e", "_array", new IdentifierExpression("items")),
            AssignField("e", "_index", new PrimitiveExpression(-1)),
            AssignField("e", "_endIndex", new MemberReferenceExpression(new IdentifierExpression("items"), "Length")),
            new VariableDeclarationStatement(new PrimitiveType("int"), "pos",
                new MemberReferenceExpression(new IdentifierExpression("e"), "_index")));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Array.ArrayEnumerator e =", output);
        Assert.Contains("int pos = e._index;", output);
    }

    [Fact]
    public void RestoresForeachFromGetEnumeratorWhileLoop()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: true,
            new VariableDeclarationStatement(
                new SimpleType("IEnumerator"),
                "e",
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("items"), "GetEnumerator"))),
            new WhileStatement(
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("e"), "MoveNext")),
                new BlockStatement
                {
                    new VariableDeclarationStatement(
                        new PrimitiveType("string"),
                        "item",
                        new CastExpression(new PrimitiveType("string"),
                            new MemberReferenceExpression(new IdentifierExpression("e"), "Current"))),
                    new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), new IdentifierExpression("item"))),
                }));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("foreach (string item in items)", output);
        Assert.DoesNotContain("GetEnumerator", output);
    }

    [Fact]
    public void RestoresForLoopFromWhileWithIncrementStep()
    {
        var tree = TreeWithBody(
            includeCollectionsUsing: false,
            new VariableDeclarationStatement(new PrimitiveType("int"), "i", new PrimitiveExpression(0)),
            new WhileStatement(
                new BinaryOperatorExpression(new IdentifierExpression("i"), BinaryOperatorType.LessThan, new IdentifierExpression("n")),
                new BlockStatement
                {
                    new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), new IdentifierExpression("i"))),
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("i"),
                        new BinaryOperatorExpression(new IdentifierExpression("i"), BinaryOperatorType.Add, new PrimitiveExpression(1)))),
                }));

        ForeachRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("for (int i = 0; i < n; i++)", output);
    }

    private static AstType ArrayEnumeratorType() => new MemberType(new SimpleType("Array"), "ArrayEnumerator");

    private static ExpressionStatement AssignField(string varName, string field, Expression value) =>
        new(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression(varName), field),
            value));

    private static InvocationExpression MoveNextCall(string varName) =>
        new(new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(new SimpleType("IEnumerator"), new IdentifierExpression(varName))),
            "MoveNext"));

    private static SyntaxTree TreeWithBody(bool includeCollectionsUsing, params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var stmt in statements) body.Add(stmt);
        var tree = new SyntaxTree();
        if (includeCollectionsUsing)
            tree.Members.Add(new UsingDeclaration("System.Collections"));
        tree.Members.Add(new TypeDeclaration
        {
            Name = "C",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "M",
                    ReturnType = new PrimitiveType("void"),
                    Body = body,
                },
            },
        });
        return tree;
    }

    private static string Render(SyntaxTree tree)
    {
        var sb = new StringBuilder();
        tree.AcceptVisitor(new CSharpOutputVisitor(new StringWriter(sb), FormattingOptionsFactory.CreateAllman()));
        return sb.ToString();
    }
}
