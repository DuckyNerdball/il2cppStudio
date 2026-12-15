using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Xunit;

namespace Il2CppStudio.Tests;

public sealed class ScopeRepairTests
{
    [Fact]
    public void DoesNotHoistLocalsDeclaredInsideLambdas()
    {
        var spanType = new SimpleType("ReadOnlySpan", new PrimitiveType("char"));
        LambdaExpression MakeLambda() => new()
        {
            Parameters = { new ParameterDeclaration { Name = "code" } },
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(spanType.Clone(), "format", new DefaultValueExpression(spanType.Clone())),
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), new IdentifierExpression("format"))),
            },
        };

        var body = new BlockStatement
        {
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Register"), MakeLambda())),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Register"), MakeLambda())),
        };

        var known = ScopeRepair.KnownLocals(body, []);
        ScopeRepair.Run(body, known);

        var output = Render(body);
        Assert.DoesNotContain("{\n\tReadOnlySpan<char> format", output);
        Assert.Equal(2, CountOccurrences(output, "ReadOnlySpan<char> format = default(ReadOnlySpan<char>);"));
    }

    [Fact]
    public void StillHoistsOuterLocalsCapturedByLambdas()
    {
        var body = new BlockStatement
        {
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Register"),
                new LambdaExpression
                {
                    Body = new BlockStatement
                    {
                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("done"), new PrimitiveExpression(true))),
                    },
                })),
        };

        var known = new Dictionary<string, AstType>(StringComparer.Ordinal) { ["done"] = new PrimitiveType("bool") };
        ScopeRepair.Run(body, known);

        var output = Render(body);
        Assert.Contains("bool done = default(bool);", output);
    }

    private static string Render(AstNode node)
    {
        using var writer = new StringWriter();
        node.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString().Replace("\r\n", "\n");
    }

    private static int CountOccurrences(string text, string needle)
    {
        var count = 0;
        var idx = 0;
        while ((idx = text.IndexOf(needle, idx, StringComparison.Ordinal)) >= 0)
        {
            count++;
            idx += needle.Length;
        }
        return count;
    }
}
