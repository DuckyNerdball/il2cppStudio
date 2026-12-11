using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Coroutines;

namespace Il2CppStudio.Tests;

public sealed class CoroutineTransformTests
{
    [Fact]
    public void Reconstructs_SwitchWithTrailingStateReturn_LikeAfterFollow()
    {
        var tree = new SyntaxTree();

        var smType = new TypeDeclaration
        {
            Name = "<afterFollow>d__115",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("<>1__state") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("object"),
                    Variables = { new VariableInitializer("<>2__current") },
                },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new InvocationExpression(
                                            new MemberReferenceExpression(new IdentifierExpression("Debug"), "Log"),
                                            new PrimitiveExpression("Now Move On!!"))),
                                        new BreakStatement(),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>2__current"),
                                            new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(8f)))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(1))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new IdentifierExpression("num"),
                            BinaryOperatorType.Equality,
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };

        var outer = new TypeDeclaration
        {
            Name = "AIfollow",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "afterFollow",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(
                            new SimpleType("<afterFollow>d__115"),
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };

        tree.Members.Add(outer);

        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.Equal(1, rebuilt);
        Assert.Empty(reasons);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Empty(outer.Members.OfType<TypeDeclaration>());
        Assert.Contains("yield return new WaitForSeconds(8f);", output);
        Assert.Contains("Debug.Log(\"Now Move On!!\");", output);
        Assert.DoesNotContain("class <afterFollow>d__115", output);
    }

    private static (TypeDeclaration Outer, MethodDeclaration Factory) FactorySite(bool withDeadLocal)
    {
        var factory = new MethodDeclaration
        {
            Name = "LeaveProc",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement(),
        };
        var body = new BlockStatement();
        if (withDeadLocal)
            body.Statements.Add(new VariableDeclarationStatement(new SimpleType("LifecycleManager"), "instance",
                new MemberReferenceExpression(new IdentifierExpression("NonMonoSingleton"), "Instance")));
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("<LeaveProc>d__145"), "d",
            new ObjectCreateExpression(new SimpleType("<LeaveProc>d__145"), new PrimitiveExpression(0))));
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("d"), "<>1__state"),
            AssignmentOperatorType.Assign, new PrimitiveExpression(0))));
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("StartCoroutine"), new IdentifierExpression("d"))));
        var outer = new TypeDeclaration { Name = "LifecycleManager", ClassType = ClassType.Class };
        outer.Members.Add(factory);
        outer.Members.Add(new MethodDeclaration
        {
            Name = "LeaveRoom",
            Modifiers = Modifiers.Static,
            ReturnType = new PrimitiveType("void"),
            Body = body,
        });
        return (outer, factory);
    }

    private static string RenderTree(SyntaxTree tree)
    {
        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    [Fact]
    public void FactoryCallSites_RecoversReceiverFromDeadLocal()
    {
        // The compiler elides the <>4__this store when MoveNext never reads it; the singleton
        // load survives as a dead local and becomes the folded call's receiver.
        var (outer, factory) = FactorySite(withDeadLocal: true);
        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        var collapsed = FactoryCallSites.Collapse(outer, "<LeaveProc>d__145", factory);

        Assert.Equal(1, collapsed);
        Assert.Contains("instance.LeaveProc()", RenderTree(tree));
    }

    [Fact]
    public void FactoryCallSites_SkipsStaticSiteWithoutRecoverableReceiver()
    {
        // No store and no dead local: inventing a default receiver would be wrong, so the raw
        // state-machine construction stands (and keeps the machine class referenced).
        var (outer, factory) = FactorySite(withDeadLocal: false);
        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        var collapsed = FactoryCallSites.Collapse(outer, "<LeaveProc>d__145", factory);

        Assert.Equal(0, collapsed);
        Assert.Contains("new <LeaveProc>d__145(0)", RenderTree(tree));
    }

    [Fact]
    public void SelectFactory_MatchesExplicitInterfaceImplementationByTrailingSegment()
    {
        // The machine is named after the full interface method (dashes), the factory's
        // AST name is the dotted explicit form: trailing segments must meet.
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<App-UI-Widgets-IWidget-Close>d__36",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("<>1__state") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("object"),
                    Variables = { new VariableInitializer("<>2__current") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("float"),
                    Variables = { new VariableInitializer("time") },
                },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new InvocationExpression(
                                            new MemberReferenceExpression(new IdentifierExpression("Debug"), "Log"),
                                            new PrimitiveExpression("Now Move On!!"))),
                                        new BreakStatement(),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>2__current"),
                                            new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(8f)))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(1))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new IdentifierExpression("num"),
                            BinaryOperatorType.Equality,
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "App.UI.Widgets.IWidget.Close",
                    ReturnType = new SimpleType("IEnumerator"),
                    Parameters =
                    {
                        new ParameterDeclaration { Type = new PrimitiveType("float"), Name = "time" },
                    },
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(
                            new SimpleType("<App-UI-Widgets-IWidget-Close>d__36"),
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };
        tree.Members.Add(outer);

        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        Assert.Contains("yield return", RenderTree(tree));
    }
}
