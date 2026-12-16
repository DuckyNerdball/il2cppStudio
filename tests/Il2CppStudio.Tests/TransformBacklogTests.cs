using System.Collections;
using System.Text;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>Behavioral coverage for the transform files the backlog listed as name-only untested.</summary>
public sealed class TransformBacklogTests
{
    [Fact]
    public void InheritedStaticSimplifierDropsBaseQualifierAndKeepsShadowedMemberQualified()
    {
        using var pe = new PEFile(typeof(BacklogStaticBase).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var baseDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogStaticBase));
        var derivedDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogStaticDerived));
        var shadowedDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogShadowDerived));
        var compute = baseDef.Methods.Single(m => m.Name == nameof(BacklogStaticBase.Compute));

        var simplified = BuildStaticCallTree(derivedDef, baseDef, compute);
        InheritedStaticSimplifier.Apply(simplified);
        var simplifiedText = Render(simplified);
        Assert.Contains("Compute(1);", simplifiedText);
        Assert.DoesNotContain("BacklogStaticBase.Compute", simplifiedText);

        var shadowed = BuildStaticCallTree(shadowedDef, baseDef, compute);
        InheritedStaticSimplifier.Apply(shadowed);
        Assert.Contains("BacklogStaticBase.Compute(1);", Render(shadowed));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryNamesAUniqueVoidMethodAndLeavesAmbiguity()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var ambiguousDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogAmbiguousSink));
        var stringType = compilation.FindType(KnownTypeCode.String);

        var tree = Tree(new ExpressionStatement(IndirectCall("sink", sinkDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("indirect@", output);

        var ambiguousTree = Tree(new ExpressionStatement(IndirectCall("sink", ambiguousDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(ambiguousTree);
        Assert.Contains("indirect@", Render(ambiguousTree));
    }

    [Fact]
    public void InlinedGetterRestorerRenamesAFieldReadToMatchingPublicProperty()
    {
        using var pe = new PEFile(typeof(BacklogGetterSource).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sourceDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogGetterSource));
        var field = sourceDef.Fields.Single(f => f.Name == "m_Size");

        var sink = new IdentifierExpression("source");
        sink.AddAnnotation(new ResolveResult(sourceDef));
        var access = new MemberReferenceExpression(sink, "m_Size");
        access.AddAnnotation(new MemberResolveResult(null, field));
        var tree = Tree(new ExpressionStatement(access));

        InlinedGetterRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("source.Size;", output);
        Assert.DoesNotContain("m_Size", output);
    }

    [Fact]
    public void InterfaceImplementationWidenerMakesANonPublicImplicitImplementationPublic()
    {
        using var pe = new PEFile(typeof(BacklogWidenImpl).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogWidenImpl"));
        var ping = tree.Descendants.OfType<MethodDeclaration>().Single(m => m.Name == "Ping");
        ping.Modifiers = Modifiers.Protected;

        InterfaceImplementationWidener.Apply(tree);

        Assert.True(ping.Modifiers.HasFlag(Modifiers.Public));
        Assert.False(ping.Modifiers.HasFlag(Modifiers.Protected));
        Assert.Contains("public void Ping", Render(tree));
    }

    [Fact]
    public void InlinedCallTemplatesTemplateExtractorFindsPureExpressionAndPropertyGetterTemplates()
    {
        using var pe = new PEFile(typeof(BacklogTemplates).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogTemplates"));

        var templates = TemplateExtractor.ExtractFromType(tree);

        Assert.Contains(templates, t => t.Name == nameof(BacklogTemplates.Double) && t.IsStatic
            && t.Parameters.Count == 1 && t.PureReturnExpression is not null);
        Assert.Contains(templates, t => t.Name == nameof(BacklogTemplates.Value) && t.IsPropertyGetter
            && t.PureReturnExpression is not null);
        var merged = TemplateExtractor.MergeTemplates(templates, templates);
        Assert.Equal(templates.Count, merged.Count);
    }

    [Fact]
    public void InlinedCallTemplatesExtractFromTypesMatchesTreeExtraction()
    {
        using var pe = new PEFile(typeof(BacklogTemplates).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogTemplates"));
        var types = AstWalk.Collect<TypeDeclaration>(tree);

        var fromTree = TemplateExtractor.ExtractFromType(tree);
        var fromTypes = TemplateExtractor.ExtractFromTypes(types);

        Assert.Equal(
            fromTree.Select(t => (t.DeclaringTypeFullName, t.Name, t.IsPropertyGetter)),
            fromTypes.Select(t => (t.DeclaringTypeFullName, t.Name, t.IsPropertyGetter)));
    }

    [Fact]
    public void StructPropertyStoreHoisterHoistsRepeatedStoresAndWritesBackOnce()
    {
        using var pe = new PEFile(typeof(BacklogVector).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogHolder));
        var property = holderDef.Properties.Single(p => p.Name == nameof(BacklogHolder.MoveDirection));

        var movement = new IdentifierExpression("movement");
        movement.AddAnnotation(new ResolveResult(holderDef));
        Statement Store(string field, int value)
        {
            var propertyAccess = new MemberReferenceExpression(new IdentifierExpression("movement"), nameof(BacklogHolder.MoveDirection));
            propertyAccess.AddAnnotation(new MemberResolveResult(null, property));
            return new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(propertyAccess, field),
                AssignmentOperatorType.Assign,
                new PrimitiveExpression(value)));
        }
        var tree = Tree(Store("x", 1), Store("y", 2));

        StructPropertyStoreHoister.Apply(tree);

        var output = Render(tree);
        Assert.Contains("BacklogVector moveDirection = movement.MoveDirection;", output);
        Assert.Contains("moveDirection.x = 1;", output);
        Assert.Contains("moveDirection.y = 2;", output);
        Assert.Contains("movement.MoveDirection = moveDirection;", output);
    }

    private static SyntaxTree BuildStaticCallTree(ITypeDefinition enclosing, ITypeDefinition baseDef, IMethod compute)
    {
        var baseRef = new TypeReferenceExpression(new SimpleType(nameof(BacklogStaticBase)));
        baseRef.AddAnnotation(new TypeResolveResult(baseDef));
        var member = new MemberReferenceExpression(baseRef, nameof(BacklogStaticBase.Compute));
        member.AddAnnotation(new MemberResolveResult(null, compute));
        var call = new InvocationExpression(member, new PrimitiveExpression(1));
        call.AddAnnotation(new InvocationResolveResult(null, compute));
        var tree = Tree(new ExpressionStatement(call));
        ((TypeDeclaration)tree.Members.First()).Name = enclosing.Name;
        ((TypeDeclaration)tree.Members.First()).AddAnnotation(new TypeResolveResult(enclosing));
        return tree;
    }

    private static InvocationExpression IndirectCall(string receiverName, ITypeDefinition receiverDef, IType stringType)
    {
        var receiver = new IdentifierExpression(receiverName);
        receiver.AddAnnotation(new ResolveResult(receiverDef));
        var reinterpret = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("long")),
            receiver);
        var argument = new PrimitiveExpression("hello");
        argument.AddAnnotation(new ResolveResult(stringType));
        var call = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("indirect@1234"), reinterpret, argument, new PrimitiveExpression(0L));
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

internal class BacklogStaticBase
{
    public static int Compute(int value) => value + 1;
}

internal class BacklogStaticDerived : BacklogStaticBase
{
}

internal class BacklogShadowDerived : BacklogStaticBase
{
    public static new int Compute(int value) => value;
}

internal interface BacklogInterfaceSink
{
    void Report(string message);
}

internal interface BacklogAmbiguousSink
{
    void Report(IComparable value);
    void Report(IEnumerable<char> value);
}

internal class BacklogGetterSource
{
    private int m_Size = 1;
    public int Size => m_Size;
}

internal interface IBacklogWiden
{
    void Ping();
}

internal class BacklogWidenImpl : IBacklogWiden
{
    public void Ping() { }
}

internal class BacklogTemplates
{
    private int _value = 1;
    public int Value => _value;
    public static int Double(int value) => value * 2;
}

internal struct BacklogVector
{
    public int x;
    public int y;
    public BacklogVector(int x, int y) { this.x = x; this.y = y; }
}

internal class BacklogHolder
{
    public BacklogVector MoveDirection { get; set; }
}
