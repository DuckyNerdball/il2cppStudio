using System.Reflection;
using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;

namespace Il2CppStudio.Tests;

/// <summary>
/// The pattern pass is a sequence of independent repairs, so the contract worth pinning is the order they run in, that
/// each entry still names a real repair, and that running the pass over its own output changes nothing.
/// </summary>
public sealed class CompilePatternTests
{
    private static readonly string[] ExpectedOrder =
    [
        "RepairPointerIdentifiers",
        "RepairPointerTypes",
        "RepairAbstractConstructions",
        "RepairConstructorBodies",
        "RepairBaseInitializers",
        "RepairNullCasts",
        "RepairAsExpressions",
        "RepairReadonlyAssignments",
        "RepairInvocations",
        "RepairRefReturns",
        "RepairRefArguments",
        "RepairStringInternals",
        "RepairInstanceStatements",
        "RepairOpenGenericReceivers",
        "RepairMemberReferences",
        "RepairStaticFieldInitializers",
        "RepairStaticDefaults",
        "RepairBitNotPatterns",
        "RepairBooleanCasts",
        "RepairFunctionPointerDelegates",
        "NormalizeSwitchLabelTypes",
        "RenameCollidingEventBackingFields",
    ];

    [Fact]
    public void RepairsRunInThePinnedOrder()
    {
        var tree = Tree(new ExpressionStatement(new IdentifierExpression("ready")));

        var order = CompilePatterns.Steps(
                CompilePatterns.PatternNodes.Collect(tree), CompilePatterns.BclNodes.Collect(tree), tree, null)
            .Select(step => step.Name)
            .ToArray();

        Assert.Equal(ExpectedOrder, order);
    }

    [Fact]
    public void EveryPinnedStepNamesARealRepair()
    {
        var repairs = typeof(CompilePatterns)
            .GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic)
            .Concat(typeof(PatternBclRepair).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic))
            .Select(method => method.Name)
            .ToHashSet(StringComparer.Ordinal);

        Assert.All(ExpectedOrder, name => Assert.Contains(name, repairs));
    }

    [Fact]
    public void SecondRunChangesNothing()
    {
        // A null literal cast and an `as` cast are the shapes the pass rewrites; the point is that the first run leaves
        // nothing behind for the second one to match.
        var cast = new CastExpression(new SimpleType("Target"), new NullReferenceExpression());
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, cast)));

        CompilePatterns.Apply(tree, default, null);
        var once = Render(tree);
        CompilePatterns.Apply(tree, default, null);

        Assert.Equal(once, Render(tree));
    }

    [Fact]
    public void ReinterpretFixupsSecondRunChangesNothing()
    {
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new CastExpression(new PrimitiveType("nint"),
                new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("value"))),
            typeArgument: new PrimitiveType("int"))));
        AddLocal(tree, new PrimitiveType("int"), "value");

        ReinterpretFixups.Apply(tree);
        var once = Render(tree);
        ReinterpretFixups.Apply(tree);
        Assert.Equal(once, Render(tree));

        // The address existed only to reach the object parameter, so the value itself is the argument.
        Assert.Contains("Reinterpret<int>(value)", once);
        Assert.DoesNotContain("&value", once);
    }

    [Fact]
    public void RefLikeArgumentBecomesTheDefaultOfTheTargetType()
    {
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new IdentifierExpression("buffer"), typeArgument: new SimpleType("MyStruct"))));
        AddLocal(tree, new SimpleType("Span"), "buffer");

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("default(MyStruct)", output);
        Assert.DoesNotContain("Reinterpret<MyStruct>(buffer)", output);
    }

    [Fact]
    public void ResolvedEnumValueFoldsToACast()
    {
        var argument = new IdentifierExpression("mode");
        argument.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new EnumStub("Mode")));
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret", argument, typeArgument: new PrimitiveType("int"))));
        AddLocal(tree, new SimpleType("Mode"), "mode");

        ReinterpretFixups.FoldEnums(tree);

        var output = Render(tree);
        Assert.Contains("(int)mode", output);
        Assert.DoesNotContain("Reinterpret<int>", output);
    }

    [Fact]
    public void EnumValueKeepsANonPrimitiveReinterpret()
    {
        var argument = new IdentifierExpression("mode");
        argument.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new EnumStub("Mode")));
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret", argument, typeArgument: new SimpleType("Vector3"))));
        AddLocal(tree, new SimpleType("Mode"), "mode");

        ReinterpretFixups.FoldEnums(tree);

        Assert.Contains("Reinterpret<Vector3>(mode)", Render(tree));
    }

    [Fact]
    public void MemberOfANonGenericSystemTypeIsNotReplacedByZero()
    {
        // `System.Math.PI` is a public const, but the reference view the pattern pass sees can miss the member (it did
        // for every Math.PI in the corpus). A non-generic receiver names its members literally, so a miss is not the
        // unresolved instantiation this repair is for - rewriting it zeroed every camera angle and MoonSharp constant.
        var pi = new MemberReferenceExpression(new IdentifierExpression("Math"), "PI");
        pi.Target.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new ClassStub("Math", "System")));
        var cast = new CastExpression(new PrimitiveType("float"), pi);
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("angle"), AssignmentOperatorType.Assign, cast)));
        AddLocal(tree, new PrimitiveType("float"), "angle");

        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("(float)Math.PI", Render(tree));
    }

    /// <summary>A class with no metadata behind it, for the receiver type the pattern pass has to look members up on.</summary>
    private sealed class ClassStub(string name, string ns) :
        ICSharpCode.Decompiler.TypeSystem.Implementation.UnknownType(name, ns, 0, false)
    {
        public override ICSharpCode.Decompiler.TypeSystem.TypeKind Kind =>
            ICSharpCode.Decompiler.TypeSystem.TypeKind.Class;
    }

    /// <summary>An enum with no metadata behind it: the fold only reads <see cref="ICSharpCode.Decompiler.TypeSystem.IType.Kind"/>.</summary>
    private sealed class EnumStub(string name) :
        ICSharpCode.Decompiler.TypeSystem.Implementation.UnknownType(name, "Tests", 0, false)
    {
        public override ICSharpCode.Decompiler.TypeSystem.TypeKind Kind =>
            ICSharpCode.Decompiler.TypeSystem.TypeKind.Enum;
    }

    [Theory]
    [InlineData("int", false)]
    [InlineData("long", false)]
    [InlineData("uint", false)]
    public void ReinterpretOfAnUnresolvedValueIsLeftAlone(string target, bool folded)
    {
        // Without a resolved enum type there is nothing to convert; a declared-type guess would fold enum arrays, which
        // do not compile as a cast.
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new IdentifierExpression("values"), typeArgument: new PrimitiveType(target))));
        var enumArray = new ComposedType { BaseType = new SimpleType("MyEnum") };
        enumArray.ArraySpecifiers.Add(new ArraySpecifier());
        AddLocal(tree, enumArray, "values");

        ReinterpretFixups.FoldEnums(tree);

        var output = Render(tree);
        Assert.Equal(folded, !output.Contains("Reinterpret<" + target + ">(values)"));
    }

    private static void AddLocal(SyntaxTree tree, AstType type, string name)
    {
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.Body!.Statements.InsertAfter(method.Body.Statements.FirstOrDefault(),
            new VariableDeclarationStatement(type, name, new DefaultValueExpression(type.Clone())));
    }

    private static InvocationExpression Invoke(string name, Expression argument, AstType? typeArgument = null)
    {
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), name);
        if (typeArgument is not null) target.TypeArguments.Add(typeArgument);
        var call = new InvocationExpression(target);
        call.Arguments.Add(argument);
        return call;
    }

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
