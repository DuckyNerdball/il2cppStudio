using System.Collections.Generic;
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
using Il2CppStudio.Core.Decompilation.Transforms.Casts;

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

    [Theory]
    [InlineData(nameof(ArgumentLabelFixture.SetFlag), "stale", false)]
    [InlineData(nameof(ArgumentLabelFixture.SetFlag), "enabled", true)]
    [InlineData(nameof(ArgumentLabelFixture.SetOverloadedFlag), "stale", true)]
    public void SingleArgumentLabelUsesTypedReceiverSignature(string member, string label, bool staysNamed)
    {
        using var pe = new PEFile(typeof(ArgumentLabelFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var type = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ArgumentLabelFixture));
        var receiver = new IdentifierExpression("receiver");
        receiver.AddAnnotation(new ResolveResult(type));
        var call = new InvocationExpression(new MemberReferenceExpression(receiver, member),
            Named(label, new PrimitiveExpression(false)));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Equal(staysNamed, call.Arguments.Single() is NamedArgumentExpression);
    }

    private sealed class ArgumentLabelFixture
    {
        public void SetFlag(bool enabled) { }
        public void SetOverloadedFlag(bool enabled) { }
        public void SetOverloadedFlag(int flags) { }
    }

    [Theory]
    [InlineData("stale", "stale", true)]
    [InlineData("second", "second", false)]
    public void DuplicateArgumentLabelsAreDroppedOnlyWhenPositionalOrderFits(
        string firstLabel, string secondLabel, bool dropped)
    {
        var call = new InvocationExpression(new IdentifierExpression("Configure"),
            Named(firstLabel, new PrimitiveExpression(false)), Named(secondLabel, new PrimitiveExpression(true)));
        var tree = Tree(new ExpressionStatement(call));
        var method = new MethodDeclaration { Name = "Configure", ReturnType = new PrimitiveType("void") };
        method.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "first" });
        method.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "second" });
        ((TypeDeclaration)tree.Members.First()).Members.Add(method);

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Equal(dropped ? 0 : 2, call.Arguments.OfType<NamedArgumentExpression>().Count());
        var output = Render(tree);
        Assert.Contains(dropped ? "Configure(false, true)" : "Configure(second: false, second: true)", output);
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

    [Fact]
    public void MaterializeRefArguments_DeclaresTempInsideExpressionLambda()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<int, int>));

        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "value" });
        lambda.Body = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        lambda.AddAnnotation(new ResolveResult(delegateType));

        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        var lambdaStart = output.IndexOf("=>", StringComparison.Ordinal);
        var declaration = output.IndexOf("var __ref", StringComparison.Ordinal);
        Assert.True(lambdaStart >= 0, output);
        Assert.True(declaration > lambdaStart, output);
        Assert.Contains("return Helper.TryParse(ref __ref", output);
        Assert.DoesNotContain("ref 0", output);
    }

    [Fact]
    public void MaterializeRefArguments_NamedArgumentSelectsDelegateParameter()
    {
        using var pe = new PEFile(typeof(LambdaNamedArgumentFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(LambdaNamedArgumentFixture));
        var run = fixture.Methods.Single(m => m.Name == "Run");

        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "value" });
        lambda.Body = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var call = new InvocationExpression(new IdentifierExpression("Run"),
            new NamedArgumentExpression("callback", lambda));
        call.AddAnnotation(new InvocationResolveResult(new ResolveResult(fixture), run));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        Assert.Contains("callback: (int value) =>", output);
        Assert.Contains("return Helper.TryParse(ref __ref", output);
    }

    private static class LambdaNamedArgumentFixture
    {
        public static void Run(int mode, Func<int, int> callback) { }
    }

    [Fact]
    public void MaterializeRefArguments_TreatsUnsafeAsReferenceAsAssignableInsideLambda()
    {
        var unsafeType = new MemberType(new MemberType(new MemberType(new SimpleType("System"), "Runtime"),
            "CompilerServices"), "Unsafe");
        var asMethod = new MemberReferenceExpression(new TypeReferenceExpression(unsafeType), "As",
            new PrimitiveType("char"), new PrimitiveType("byte"));
        var member = new MemberReferenceExpression(new IdentifierExpression("data"), "firstChar");
        var asRef = new InvocationExpression(asMethod, new DirectionExpression(FieldDirection.Ref, member));
        var call = Invoke("Check", new DirectionExpression(FieldDirection.Ref, asRef));
        var body = new BinaryOperatorExpression(new IdentifierExpression("hasData"),
            BinaryOperatorType.ConditionalAnd, call);
        var lambda = new LambdaExpression { Body = body };
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(body, lambda.Body);
        Assert.Same(asRef, Assert.IsType<DirectionExpression>(call.Arguments.Single()).Expression);
        Assert.DoesNotContain("__ref", Render(tree));
    }

    [Fact]
    public void MaterializeRefArguments_DoesNotExpandShortCircuitLambdaForRefLiteral()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<bool>));

        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var body = new BinaryOperatorExpression(new IdentifierExpression("ready"),
            BinaryOperatorType.ConditionalAnd, call);
        var lambda = new LambdaExpression { Body = body };
        lambda.AddAnnotation(new ResolveResult(delegateType));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(body, lambda.Body);
        var output = Render(tree);
        Assert.Contains("ref 0", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_DoesNotExpandExpressionTreeLambda()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<bool>));
        var expressionType = compilation.FindType(typeof(System.Linq.Expressions.Expression<Func<bool>>));
        Assert.NotNull(expressionType);

        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var lambda = new LambdaExpression { Body = call };
        lambda.AddAnnotation(new ResolveResult(delegateType));
        var expressionAstType = new SimpleType("Expression", new SimpleType("Func", new PrimitiveType("bool")));
        expressionAstType.AddAnnotation(new TypeResolveResult(expressionType));
        var tree = Tree(new ExpressionStatement(new CastExpression(expressionAstType, lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(call, lambda.Body);
        var output = Render(tree);
        Assert.Contains("ref 0", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void DisambiguateMathRound_CastsIntegerArgsForCeilingAndFloor()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "n", new PrimitiveExpression(5)),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"), new IdentifierExpression("n"))),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"), new IdentifierExpression("n"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("Math.Ceiling((double)n)", output);
        Assert.Contains("Math.Floor((double)n)", output);
    }

    [Fact]
    public void DisambiguateMathRound_CastsLongValuedNativeOperands()
    {
        var tree = Tree(
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"),
                Invoke("Asm", new PrimitiveExpression("xmm0")))),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"),
                Invoke("CallNative", new PrimitiveExpression("sub_1")))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Math.Ceiling((double)Helper.Asm(\"xmm0\"))", output);
        Assert.Contains("Math.Floor((double)Helper.CallNative(\"sub_1\"))", output);
    }

    [Fact]
    public void ApplyLateCleanups_RemovesZeroByteCopyBlockUnaligned_And_FoldsINumberBase()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new ComposedType { BaseType = new PrimitiveType("int"), ArraySpecifiers = { new ArraySpecifier() } }, "arr",
                new ArrayCreateExpression { Type = new PrimitiveType("int"), Arguments = { new PrimitiveExpression(4) } }),
            new VariableDeclarationStatement(new PrimitiveType("int"), "byteCount",
                new BinaryOperatorExpression(new PrimitiveExpression(0), BinaryOperatorType.Multiply, new MemberReferenceExpression(new IdentifierExpression("arr"), "Length"))),
            new VariableDeclarationStatement(new PrimitiveType("byte"), "s1", new PrimitiveExpression((byte)0)),
            new VariableDeclarationStatement(new PrimitiveType("byte"), "s2", new PrimitiveExpression((byte)0)),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "CopyBlockUnaligned"),
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("s1")),
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("s2")),
                new CastExpression(new PrimitiveType("uint"), new IdentifierExpression("byteCount")))),
            new VariableDeclarationStatement(new PrimitiveType("long"), "z1",
                new InvocationExpression(new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(new SimpleType("global::System.Numerics.INumberBase<long>"), new TypeReferenceExpression(new PrimitiveType("long")))),
                    "get_Zero"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "o1",
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(
                        new MemberType(new SimpleType("System.Numerics"), "INumberBase") { TypeArguments = { new PrimitiveType("int") } },
                        new TypeReferenceExpression(new PrimitiveType("int")))),
                    "One")));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("CopyBlockUnaligned", output);
        Assert.Contains("long z1 = 0L;", output);
        Assert.Contains("int o1 = 1;", output);
    }

    [Fact]
    public void Apply_FixesOverflowEnumCast_UnityEventDelegateMismatch_And_Canon()
    {
        var tree = Tree(
            new VariableDeclarationStatement(
                new MemberType(new SimpleType("System"), "__Canon"),
                "c",
                new PrimitiveExpression(null)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("k"),
                new CastExpression(new SimpleType("KeyCode"), new PrimitiveExpression(1387274436608L)))),
            new VariableDeclarationStatement(
                new SimpleType("UnityAction") { TypeArguments = { new PrimitiveType("char"), new PrimitiveType("int") } },
                "cb",
                new NullReferenceExpression()),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(
                        new SimpleType("UnityEvent") { TypeArguments = { new PrimitiveType("object") } },
                        new NullReferenceExpression())),
                    "RemoveListener"),
                new IdentifierExpression("cb"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("__Canon", output);
        Assert.Contains("unchecked((KeyCode)1387274436608L)", output);
        Assert.Contains("UnityEvent<char, int>", output);
    }

    [Fact]
    public void Apply_RetargetsManagedPointerCasts_And_StringIntRoundTrip()
    {
        var tree = Tree(
            new ExpressionStatement(new InvocationExpression(
                new PointerReferenceExpression
                {
                    Target = new ParenthesizedExpression(new CastExpression(
                        new ComposedType { BaseType = new SimpleType("MeshInfo"), PointerRank = 1 },
                        new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new MemberReferenceExpression(new IdentifierExpression("info"), "meshInfo"))))),
                    MemberName = "SortGeometry",
                })),
            new VariableDeclarationStatement(new PrimitiveType("string"), "s",
                new CastExpression(new PrimitiveType("string"),
                    new CastExpression(new PrimitiveType("int"), new PrimitiveExpression("ok")))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("deg"),
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new UnaryOperatorExpression(
                        UnaryOperatorType.Dereference,
                        new CastExpression(new ComposedType { BaseType = new SimpleType("Quaternion"), PointerRank = 1 }, new ThisReferenceExpression()))),
                    "eulerAngles"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.AsRef<MeshInfo>(info.meshInfo).SortGeometry()", output);
        Assert.Contains("string s = \"ok\";", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<Quaternion>(this)", output);
        Assert.Contains(".eulerAngles", output);
        Assert.DoesNotContain("Quaternion*", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_OnlyRetargetsThisReceivers()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-basecast-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            AccessRelaxerTests.BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var tree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var derived = tree.Descendants.OfType<TypeDeclaration>().First(t => t.Name == "Derived");
            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            var hidden = baseDef.Methods.First(m => m.Name == "Hidden");

            MemberReferenceExpression Access(Expression inner)
            {
                var castType = new SimpleType("Base");
                castType.AddAnnotation(new TypeResolveResult(baseDef));
                var mr = new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(castType, inner)), "Hidden");
                mr.AddAnnotation(new MemberResolveResult(null, hidden));
                return mr;
            }

            var probe = new MethodDeclaration
            {
                Name = "Probe",
                ReturnType = new PrimitiveType("void"),
                Body = new BlockStatement
                {
                    new ExpressionStatement(new InvocationExpression(
                        Access(new ThisReferenceExpression()))),
                    new ExpressionStatement(new InvocationExpression(
                        Access(new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())))),
                    new ExpressionStatement(new InvocationExpression(
                        Access(new IdentifierExpression("other"))))
                }
            };
            derived.Members.Add(probe);

            CompileFixups.DropBaseCastThisReceivers(tree);

            var output = Render(tree);
            Assert.Contains("this.Hidden();", output);
            Assert.Contains("((Proto.Derived)(object)this).Hidden();", output);
            Assert.Contains("((Base)other).Hidden();", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void DropBaseCastThisReceivers_KeepsCastToPublicHiddenMemberWithoutResolveResult()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var baseDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicBase));

        var castType = new SimpleType(nameof(BaseCastPublicBase));
        castType.AddAnnotation(new TypeResolveResult(baseDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "hasSelection");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "OnSelect",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(member, AssignmentOperatorType.Assign, new PrimitiveExpression(true)))
            }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("((BaseCastPublicBase)this).hasSelection = true;", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_DropsCastToAccessibleBaseMemberWhenNotHidden()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var objectDef = compilation.FindType(KnownTypeCode.Object).GetDefinition();
        Assert.NotNull(objectDef);

        var castType = new PrimitiveType("object");
        castType.AddAnnotation(new TypeResolveResult(objectDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "MemberwiseClone");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "Copy",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(member))
            }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("this.MemberwiseClone()", output);
        Assert.DoesNotContain("((object)this)", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_DropsCastForExternalProtectedVirtualMethod()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var objectDef = compilation.FindType(KnownTypeCode.Object).GetDefinition();
        Assert.NotNull(objectDef);

        var castType = new PrimitiveType("object");
        castType.AddAnnotation(new TypeResolveResult(objectDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "Finalize");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "Cleanup",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement { new ExpressionStatement(new InvocationExpression(member)) }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("this.Finalize()", output);
        Assert.DoesNotContain("((object)this).Finalize", output);
    }

    private class BaseCastPublicBase
    {
        public bool hasSelection { get; set; }
    }

    private class BaseCastPublicMiddle : BaseCastPublicBase
    {
        public new bool hasSelection => false;
    }

    private sealed class BaseCastPublicLeaf : BaseCastPublicMiddle
    {
    }

    [Fact]
    public void DropParameterShadowingDeclarations_CollapsesNestedAncestorBlockShadowing()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("string"), "text2", new NullReferenceExpression()),
            new SwitchStatement
            {
                Expression = new IdentifierExpression("state"),
                SwitchSections =
                {
                    new SwitchSection
                    {
                        CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                        Statements =
                        {
                            new IfElseStatement(
                                new IdentifierExpression("flag"),
                                new BlockStatement
                                {
                                    new VariableDeclarationStatement(new PrimitiveType("string"), "text2", new IdentifierExpression("text")),
                                }),
                            new BreakStatement(),
                        },
                    },
                },
            });

        var repaired = LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);

        Assert.Equal(1, repaired);
        var output = Render(tree);
        Assert.Single(System.Text.RegularExpressions.Regex.Matches(output, @"string text2\b"));
        Assert.Contains("text2 = text;", output);
    }

    [Fact]
    public void BoolNormalizer_ReducesBitwiseNotLowBitCondition()
    {
        var cond = new BinaryOperatorExpression(
            new BinaryOperatorExpression(
                new UnaryOperatorExpression(UnaryOperatorType.BitNot,
                    new ConditionalExpression(
                        new IdentifierExpression("flag"),
                        new PrimitiveExpression(1u),
                        new PrimitiveExpression(0u))),
                BinaryOperatorType.BitwiseAnd,
                new PrimitiveExpression(1)),
            BinaryOperatorType.InEquality,
            new PrimitiveExpression(0));
        var tree = Tree(new IfElseStatement(cond, new BlockStatement { new ReturnStatement() }));

        BoolNormalizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("!flag", output);
        Assert.DoesNotContain("~", output);
    }

    [Fact]
    public void ApplyLateCleanups_StripsDeadPreOverwriteStructFieldStores_And_KeepsDependentOverwrite()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Handler"), "handler", new DefaultValueExpression(new SimpleType("Handler"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("handler"), "_provider"),
                new NullReferenceExpression())),
            new UnsafeStatement
            {
                Body = new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(
                        new MemberReferenceExpression(
                            new MemberReferenceExpression(new IdentifierExpression("handler"), "_chars"),
                            "_reference"),
                        new IdentifierExpression("slot"))),
                },
            },
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("handler"), "_pos"),
                new PrimitiveExpression(0))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("handler"),
                new ObjectCreateExpression(new SimpleType("Handler"), new PrimitiveExpression(53), new PrimitiveExpression(3)))),
            new VariableDeclarationStatement(new SimpleType("Handler"), "kept", new DefaultValueExpression(new SimpleType("Handler"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("kept"), "_pos"),
                new PrimitiveExpression(7))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("kept"),
                new ObjectCreateExpression(new SimpleType("Handler"), new MemberReferenceExpression(new IdentifierExpression("kept"), "_pos")))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("_provider", output);
        Assert.DoesNotContain("_reference", output);
        Assert.DoesNotContain("handler._pos", output);
        Assert.Contains("handler = new Handler(53, 3);", output);
        Assert.Contains("kept._pos = 7;", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_BoxesThroughObjectForTypeParameterValueTypeAndDelegateTargets()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var kvp = compilation.FindType(typeof(KeyValuePair<,>)).GetDefinition() is { } kvpDef
            ? (IType)new ParameterizedType(kvpDef, [intType, intType])
            : compilation.FindType(typeof(KeyValuePair<int, int>));
        var streamType = compilation.FindType(typeof(Stream));
        var actionType = compilation.FindType(typeof(Action));

        Expression Annotated(string name, IType type)
        {
            var id = new IdentifierExpression(name);
            id.AddAnnotation(new ResolveResult(type));
            return id;
        }

        // (T)stringExpression inside a generic type.
        var genericType = new TypeDeclaration { Name = "Holder", ClassType = ClassType.Class };
        genericType.TypeParameters.Add(new TypeParameterDeclaration { Name = "T" });
        var genericMethod = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("t"),
                    new CastExpression(new SimpleType("T"), Annotated("s", stringType))))
            }
        };
        genericType.Members.Add(genericMethod);
        var genericTree = new SyntaxTree();
        genericTree.Members.Add(new NamespaceDeclaration("Proto") { Members = { genericType } });

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("e"),
                new CastExpression(new MemberType(new SimpleType("System"), "Enum"), Annotated("pair", kvp)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("a"),
                new CastExpression(new MemberType(new SimpleType("System"), "Action"), Annotated("stream", streamType)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("b"),
                new CastExpression(new MemberType(new SimpleType("System"), "Action"),
                    new ConditionalExpression(new IdentifierExpression("cond"),
                        new NullReferenceExpression(),
                        Annotated("stream", streamType))))));

        CastFixups.RetargetInvalidValueCasts(genericTree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var genericOutput = Render(genericTree);
        Assert.Contains("(T)(object)s", genericOutput);
        var output = Render(tree);
        Assert.Contains("(System.Enum)(object)pair", output);
        Assert.True(output.Contains("Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Action>(stream)"), output);
        Assert.True(output.Contains("Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Action>(cond ? null : stream)"), output);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesDottedNestedTypeName()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var printed = new MemberType(new MemberType(new SimpleType("System"), "Environment"), "SpecialFolder");
        var resolved = CompileFixups.TypeFromPrinted(printed, compilation, "");

        Assert.NotNull(resolved);
        Assert.Equal(TypeKind.Enum, resolved!.Kind);
        Assert.Equal("SpecialFolder", resolved.Name);
        Assert.Equal("Environment", resolved.GetDefinition()?.DeclaringTypeDefinition?.Name);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesUnqualifiedTypeFromUsingDirective()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var printed = new SimpleType("Action");
        var tree = Tree(new VariableDeclarationStatement(printed, "callback", new NullReferenceExpression()));
        tree.Members.Add(new UsingDeclaration("System"));
        var resolved = CompileFixups.TypeFromPrinted(printed, compilation, "");

        Assert.NotNull(resolved);
        Assert.Equal(TypeKind.Delegate, resolved!.Kind);
        Assert.Equal("Action", resolved.Name);
    }

    [Fact]
    public void RetargetInvalidValueCasts_NullMixedConditionalPrefersDeclaredLocalTypeOverStaleAnnotation()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var delegateType = compilation.FindType(KnownTypeCode.Delegate);

        // The branch reads a local declared as a concrete class (`Stream asset`), while the
        // conditional carries a stale Delegate annotation that would hide CS0030.
        var branch = new IdentifierExpression("asset");
        branch.AddAnnotation(new ResolveResult(delegateType));
        var cond = new ConditionalExpression(new IdentifierExpression("cond"),
            new NullReferenceExpression(), branch);
        cond.AddAnnotation(new ResolveResult(delegateType));
        var streamAst = new MemberType(new MemberType(new SimpleType("System"), "IO"), "Stream");

        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(streamAst, "asset", new DefaultValueExpression(streamAst.Clone())),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("a"),
                    new CastExpression(new MemberType(new SimpleType("System"), "Action"), cond)))
            }
        };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Proto") { Members = { method } });

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.True(output.Contains("NativeIntrinsics.Reinterpret<System.Action>(cond ? null : asset)"), output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_NonPrimitiveStructFromCastOperandReinterprets()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(intType));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("dt"),
                new CastExpression(
                    new MemberType(new SimpleType("System"), "DateTime"),
                    new CastExpression(new PrimitiveType("long"), value)))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.DateTime>((long)value)", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_DisjointCastOnGenericAddComponent()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("floatingText"),
                new CastExpression(
                    new MemberType(new MemberType(new SimpleType("System"), "Text"), "StringBuilder"),
                    new InvocationExpression(
                        new MemberReferenceExpression(
                            new IdentifierExpression("go"),
                            "AddComponent",
                            new MemberType(new SimpleType("System"), "Exception")))))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.Text.StringBuilder>(go.AddComponent<System.Exception>())", output);
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_RewritesArrayAndAssignmentReceiverToDeclaringType()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var listDef = compilation.FindType(typeof(List<>)).GetDefinition()!;
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var listInt = new ParameterizedType(listDef, [intType]);
        var versionField = listInt.GetFields(f => !f.IsStatic && !f.DeclaringType.IsKnownType(KnownTypeCode.Object)).First();
        var exArray = new ArrayType(compilation, compilation.FindType(KnownTypeCode.Object).GetDefinition()!
            .Equals(compilation.FindType(typeof(Exception))) ? intType : compilation.FindType(typeof(Exception)));

        var readTarget = new IdentifierExpression("arr");
        readTarget.AddAnnotation(new ResolveResult(exArray));
        var readMember = new MemberReferenceExpression(readTarget, versionField.Name);
        readMember.AddAnnotation(new MemberResolveResult(null, versionField));

        var writeTarget = new IdentifierExpression("arr");
        writeTarget.AddAnnotation(new ResolveResult(exArray));
        var writeMember = new MemberReferenceExpression(writeTarget, versionField.Name);
        writeMember.AddAnnotation(new MemberResolveResult(null, versionField));

        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "v", readMember),
            new ExpressionStatement(new AssignmentExpression(writeMember, new PrimitiveExpression(1))));

        CompileFixups.RetargetDisjointFieldReceivers(tree);

        var output = Render(tree);
        Assert.Contains($"NativeIntrinsics.Reinterpret<System.Collections.Generic.List<int>>(arr).{versionField.Name}", output);
        Assert.Contains($"NativeIntrinsics.AsRef<System.Collections.Generic.List<int>>(arr).{versionField.Name} = 1;", output);
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_MaterializesObjectTypeArgsForUnparameterizedGeneric()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var listDef = compilation.FindType(typeof(List<>)).GetDefinition()!;
        var unboundField = listDef.GetFields(f => !f.IsStatic && f.DeclaringTypeDefinition == listDef).First();
        var exArray = new ArrayType(compilation, compilation.FindType(typeof(Exception)));

        var target = new IdentifierExpression("arr");
        target.AddAnnotation(new ResolveResult(exArray));
        var member = new MemberReferenceExpression(target, unboundField.Name);
        member.AddAnnotation(new MemberResolveResult(null, unboundField));

        var tree = Tree(new VariableDeclarationStatement(new PrimitiveType("int"), "v", member));

        CompileFixups.RetargetDisjointFieldReceivers(tree);

        var output = Render(tree);
        Assert.Contains($"NativeIntrinsics.Reinterpret<System.Collections.Generic.List<object>>(arr).{unboundField.Name}", output);
        Assert.DoesNotContain("<>", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_OverridesStaleObjectAnnotation_And_StructPrimitiveCasts()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var addComp = new InvocationExpression(
            new MemberReferenceExpression(
                new IdentifierExpression("go"),
                "AddComponent",
                new MemberType(new SimpleType("System"), "Exception")));
        var genericMethod = compilation.FindType(typeof(Interlocked))
            .GetMethods(m => m.Name == "Exchange" && m.TypeParameters.Count == 1)
            .First()
            .Specialize(new TypeParameterSubstitution(null, [compilation.FindType(KnownTypeCode.Object)]));
        addComp.AddAnnotation(new InvocationResolveResult(null, genericMethod));

        var guidTypeAst = new MemberType(new SimpleType("System"), "Guid");
        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("floatingText"),
                new CastExpression(
                    new MemberType(new MemberType(new SimpleType("System"), "Text"), "StringBuilder"),
                    addComp))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "d",
                new CastExpression(new PrimitiveType("double"), new DefaultValueExpression(guidTypeAst.Clone()))),
            new VariableDeclarationStatement(
                guidTypeAst.Clone(),
                "g",
                new CastExpression(guidTypeAst, new PrimitiveExpression(0.0))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.Text.StringBuilder>(go.AddComponent<System.Exception>())", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<double>(default(System.Guid))", output);
        Assert.Contains("System.Guid g = default(System.Guid);", output);
    }

    [Fact]
    public void RetargetsErasedLambdaParameterInsideDelegateCast()
    {
        var actionOfT = new SimpleType("Action", new SimpleType("T"));
        var lambda = new LambdaExpression
        {
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("object"), Name = "v" } },
            Body = new BlockStatement
            {
                new ExpressionStatement(Invoke("Use", new IdentifierExpression("v"))),
            },
        };
        var tree = Tree(new ExpressionStatement(
            Invoke("Register", new CastExpression(actionOfT, new ParenthesizedExpression(lambda)))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("(Action<T>)((T v) =>", output);
        Assert.DoesNotContain("(object v)", output);
    }

    [Fact]
    public void LeavesLambdaParameterAloneWhenMutatedOrNonObject()
    {
        var funcType = new SimpleType("Func", new SimpleType("T"), new PrimitiveType("int"), new PrimitiveType("bool"));
        var lambda = new LambdaExpression
        {
            Parameters =
            {
                new ParameterDeclaration { Type = new PrimitiveType("object"), Name = "v" },
                new ParameterDeclaration { Type = new PrimitiveType("string"), Name = "other" },
            },
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("v"), new NullReferenceExpression())),
                new ReturnStatement(new PrimitiveExpression(true)),
            },
        };
        var tree = Tree(new ExpressionStatement(
            Invoke("Register", new CastExpression(funcType, new ParenthesizedExpression(lambda)))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("(object v, string other)", output);
    }

    [Fact]
    public void RetargetArrayStoreCastsPreservesJaggedRankAndSpecializesErasedField()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var byteType = compilation.FindType(KnownTypeCode.Byte);
        var objectType = compilation.FindType(KnownTypeCode.Object);
        var byteArrayType = new ArrayType(compilation, byteType);
        var byteJaggedType = new ArrayType(compilation, byteArrayType);
        var objectArrayType = new ArrayType(compilation, objectType);
        var listDef = compilation.FindType(new FullTypeName("System.Collections.Generic.List`1")).GetDefinition()!;
        var listOfByteArray = new ParameterizedType(listDef, [byteArrayType]);

        // Case 1: already-typed jagged field (byte[][]) with outer cast byte[][] must not become byte[][][].
        var recv1 = new IdentifierExpression("l1");
        recv1.AddAnnotation(new ResolveResult(listOfByteArray));
        var lhs1 = new MemberReferenceExpression(recv1, "_items");
        lhs1.AddAnnotation(new ResolveResult(byteJaggedType));
        var rhs1 = new CastExpression(
            new TypeSystemAstBuilder().ConvertType(byteJaggedType),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("arr")));

        // Case 2: erased shared-generic field annotation (object[]) on List<byte[]> specializes to byte[][].
        var recv2 = new IdentifierExpression("l2");
        recv2.AddAnnotation(new ResolveResult(listOfByteArray));
        var lhs2 = new MemberReferenceExpression(recv2, "_items");
        lhs2.AddAnnotation(new ResolveResult(objectArrayType));
        var rhs2 = new CastExpression(
            new TypeSystemAstBuilder().ConvertType(objectArrayType),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("arr")));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(lhs1, rhs1)),
            new ExpressionStatement(new AssignmentExpression(lhs2, rhs2)));

        CastFixups.RetargetArrayStoreCasts(tree);

        var output = Render(tree);
        Assert.Contains("l1._items = Il2CppStudio.Native.NativeIntrinsics.Reinterpret<byte[][]>(arr);", output);
        Assert.Contains("l2._items = Il2CppStudio.Native.NativeIntrinsics.Reinterpret<byte[][]>(arr);", output);
        Assert.DoesNotContain("byte[][][]", output);
    }

    [Fact]
    public void MaterializeRefArguments_DropsInModifierOnNonRefPropertyAccess()
    {
        using var pe = new PEFile(typeof(PropertyHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(PropertyHolder));
        var prop = td.GetProperties(p => p.Name == "Rotation").Single();
        var field = td.GetFields(f => f.Name == "Direct").Single();

        // Non-ref property passed with `in` inside an assignment expression: `in` must be dropped.
        var propAccess = new MemberReferenceExpression(new IdentifierExpression("holder"), "Rotation");
        propAccess.AddAnnotation(new MemberResolveResult(null, prop));
        var call1 = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Helper"), "Inverse"),
            new DirectionExpression(FieldDirection.In, propAccess));

        // Field passed with `in`: stays `in holder.Direct`.
        var fieldAccess = new MemberReferenceExpression(new IdentifierExpression("holder"), "Direct");
        fieldAccess.AddAnnotation(new MemberResolveResult(null, field));
        var call2 = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Helper"), "Inverse"),
            new DirectionExpression(FieldDirection.In, fieldAccess));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), call1)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"), call2)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        Assert.Contains("a = Helper.Inverse(holder.Rotation);", output);
        Assert.Contains("b = Helper.Inverse(in holder.Direct);", output);
    }

    private sealed class PropertyHolder
    {
        public int Direct = 0;
        public int Rotation => Direct;
    }

    [Fact]
    public void RetargetInvalidValueCasts_ValueTupleScalarCastRecoversItem1()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var tupleType = new TupleType(compilation, [intType, intType], default);

        // Exact-match scalar cast: `(int)(pair)` -> `pair.Item1`.
        var pair1 = new IdentifierExpression("pair");
        pair1.AddAnnotation(new ResolveResult(tupleType));
        var cast1 = new CastExpression(new PrimitiveType("int"), new ParenthesizedExpression(pair1));

        // Different-width scalar cast: `(long)(pair)` -> `(long)pair.Item1`.
        var pair2 = new IdentifierExpression("pair");
        pair2.AddAnnotation(new ResolveResult(tupleType));
        var cast2 = new CastExpression(new PrimitiveType("long"), new ParenthesizedExpression(pair2));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), cast1)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"), cast2)));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("a = pair.Item1;", output);
        Assert.Contains("b = (long)pair.Item1;", output);
        Assert.DoesNotContain("(int)", output);
    }

    [Fact]
    public void Apply_AnonymousMethodInObjectCreate_OnlySpellsEmptyParamsForZeroArgDelegate()
    {
        using var pe = new PEFile(typeof(DelegateCtorHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(DelegateCtorHolder));
        var unaryCtor = td.GetConstructors().Single(c => c.Parameters.Count == 1 && c.Parameters[0].Type.TypeArguments.Count == 1);
        var nullaryCtor = td.GetConstructors().Single(c => c.Parameters.Count == 1 && c.Parameters[0].Type.TypeArguments.Count == 0);

        // 1-arg delegate ctor (`Action<int>`): must stay `delegate { }` (not `delegate()`).
        var unaryAnon = new AnonymousMethodExpression { HasParameterList = false, Body = new BlockStatement() };
        var unaryOce = new ObjectCreateExpression(new SimpleType(nameof(DelegateCtorHolder)), unaryAnon);
        unaryOce.AddAnnotation(new InvocationResolveResult(null, unaryCtor));

        // 0-arg delegate ctor (`Action`): keeps `delegate()` to disambiguate overloads like `new Thread(...)`.
        var nullaryAnon = new AnonymousMethodExpression { HasParameterList = false, Body = new BlockStatement() };
        var nullaryOce = new ObjectCreateExpression(new SimpleType(nameof(DelegateCtorHolder)), nullaryAnon);
        nullaryOce.AddAnnotation(new InvocationResolveResult(null, nullaryCtor));

        var tree = Tree(
            new ExpressionStatement(unaryOce),
            new ExpressionStatement(nullaryOce));

        CompileFixups.Apply(tree);

        Assert.False(unaryAnon.HasParameterList);
        Assert.True(nullaryAnon.HasParameterList);
    }

    [Fact]
    public void Apply_IteratorFactoryFold_LeavesOrdinaryResultFieldStoreAlone()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var getSetting = td.GetMethods(m => m.Name == nameof(FactoryHolder.GetSetting)).Single();

        var call = Invoke("GetSetting", new IdentifierExpression("id"));
        call.AddAnnotation(new InvocationResolveResult(null, getSetting));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "setting", call);
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("setting"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GetSetting(id)", output);
        Assert.DoesNotContain("GetSetting(id, id)", output);
        Assert.Contains("setting.id = id", output);
    }

    [Fact]
    public void Apply_IteratorFactoryFold_FoldsMissingArgumentsIntoIteratorFactoryCall()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var makeEnumerator = td.GetMethods(m => m.Name == nameof(FactoryHolder.MakeEnumerator)).Single();

        var call = Invoke("MakeEnumerator");
        call.AddAnnotation(new InvocationResolveResult(null, makeEnumerator));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "routine", call);
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("MakeEnumerator(id)", output);
        Assert.DoesNotContain("routine.id = id", output);
    }

    [Fact]
    public void Apply_UnresolvedDelegateWithAsmTargetKeepsAsmProvenance()
    {
        var call = new ObjectCreateExpression(new SimpleType("Callback"),
            new ThisReferenceExpression(),
            new CastExpression(new PrimitiveType("nint"),
                Invoke("Asm", new PrimitiveExpression("vtable[14].method"))));
        var tree = Tree(new ExpressionStatement(Invoke("Register", call)));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Callback>", output);
        Assert.Contains("Asm(\"vtable[14].method\")", output);
        Assert.DoesNotContain("new Callback", output);
    }

    [Fact]
    public void Apply_IteratorFactoryFold_SkipsNativeHousekeepingGuard()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var makeEnumerator = td.GetMethods(m => m.Name == nameof(FactoryHolder.MakeEnumerator)).Single();

        var call = Invoke("MakeEnumerator");
        call.AddAnnotation(new InvocationResolveResult(null, makeEnumerator));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "routine", call);
        var guardBody = new BlockStatement();
        guardBody.Statements.Add(new ExpressionStatement(new IdentifierExpression("routine")));
        var guard = new IfElseStatement
        {
            Condition = new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("int"), Invoke("Asm", new PrimitiveExpression("global_123"))),
                BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            TrueStatement = guardBody,
        };
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, guard, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("MakeEnumerator(id)", output);
        Assert.DoesNotContain("routine.id = id", output);
    }

    [Fact]
    public void RestoreBaseConstructorInitializers_SkipsNativeHousekeepingPrefix()
    {
        var type = new TypeDeclaration { Name = "Derived", ClassType = ClassType.Class };
        var ctor = new ConstructorDeclaration { Name = "Derived", Modifiers = Modifiers.Public };
        ctor.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "x" });
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(Invoke("Stmt", new PrimitiveExpression("native init"))));
        body.Statements.Add(new IfElseStatement
        {
            Condition = new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("int"), Invoke("Asm", new PrimitiveExpression("global_123"))),
                BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            TrueStatement = new BlockStatement(),
        });
        var baseCall = new InvocationExpression(new MemberReferenceExpression(new BaseReferenceExpression(), "_ctor"));
        baseCall.Arguments.Add(new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("x")));
        baseCall.Arguments.Add(new NamedArgumentExpression("flag", new PrimitiveExpression(true)));
        body.Statements.Add(new ExpressionStatement(baseCall));
        ctor.Body = body;
        type.Members.Add(ctor);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.RestoreBaseConstructorInitializers(tree);

        var output = Render(tree);
        Assert.Contains(": base(ref x, flag: true)", output);
        Assert.DoesNotContain("_ctor", output);
    }

    [Fact]
    public void RepairErasedArguments_CastsReinterpretedObjectForPointerReceiver()
    {
        InvocationExpression Reinterpret(Expression argument, AstType typeArgument)
        {
            var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
            target.TypeArguments.Add(typeArgument);
            return new InvocationExpression(target, argument);
        }
        var floatRep = Reinterpret(Invoke("Asm", new PrimitiveExpression("*(V_5 + 0x8)")), new PrimitiveType("float"));
        var objectArg = Reinterpret(floatRep, new PrimitiveType("object"));
        var listType = CollectionType("UnsafeList", new PrimitiveType("int"));
        var receiver = new CastExpression(new ComposedType { BaseType = listType, PointerRank = 1 },
            new IdentifierExpression("list"));
        var call = new InvocationExpression(new PointerReferenceExpression { Target = receiver, MemberName = "Add" });
        call.Arguments.Add(objectArg);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree);

        var output = Render(tree);
        Assert.Contains("Add((int)", output);
        Assert.DoesNotContain("Reinterpret<object>", output);
        Assert.Contains("Asm(\"*(V_5 + 0x8)\")", output);
    }

    [Fact]
    public void RepairErasedArguments_CastsReinterpretedObjectForResolvedGenericPointerReceiver()
    {
        using var pe = new PEFile(typeof(GenericPointerList<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericPointerList<>));
        var add = td.GetMethods(m => m.Name == nameof(GenericPointerList<int>.Add)).Single();

        InvocationExpression Reinterpret(Expression argument, AstType typeArgument)
        {
            var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
            target.TypeArguments.Add(typeArgument);
            return new InvocationExpression(target, argument);
        }
        var floatRep = Reinterpret(Invoke("Asm", new PrimitiveExpression("*(V_5 + 0x8)")), new PrimitiveType("float"));
        var objectArg = Reinterpret(floatRep, new PrimitiveType("object"));
        var listType = CollectionType(nameof(GenericPointerList<>), new PrimitiveType("int"));
        var receiver = new CastExpression(new ComposedType { BaseType = listType, PointerRank = 1 },
            new IdentifierExpression("list"));
        var target = new PointerReferenceExpression { Target = receiver, MemberName = "Add" };
        target.AddAnnotation(new MemberResolveResult(null, add));
        var call = new InvocationExpression(target);
        call.Arguments.Add(objectArg);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Add((int)", output);
        Assert.DoesNotContain("Reinterpret<object>", output);
        Assert.Contains("Asm(\"*(V_5 + 0x8)\")", output);
    }

    [Fact]
    public void Apply_DelegateCreationOnTypeParameterCast_KeepsAsmTarget()
    {
        var method = new MethodDeclaration { Name = "Make", ReturnType = new PrimitiveType("void"), Modifiers = Modifiers.Public };
        method.TypeParameters.Add(new TypeParameterDeclaration { Name = "T" });
        var cast = new CastExpression(new SimpleType("T"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("num")));
        var group = new MemberReferenceExpression(cast, "GetAllObjectsAsyncInternal");
        var oce = new ObjectCreateExpression(new SimpleType("Func"), group);
        method.Body = new BlockStatement();
        method.Body.Statements.Add(new VariableDeclarationStatement(new SimpleType("Func"), "callback", oce));
        var type = new TypeDeclaration { Name = "Holder", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Func>", output);
        Assert.Contains("Asm(\"(T)(object)num.GetAllObjectsAsyncInternal\")", output);
        Assert.DoesNotContain("new Func", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnInterfaceLocal_UsesThis()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        var decl = new VariableDeclarationStatement(new SimpleType("IEnumerator"), "routine", new DefaultValueExpression(new SimpleType("IEnumerator")));
        body.Statements.Add(decl);
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("this.__4__this", output);
        Assert.DoesNotContain("routine.__4__this", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnConcreteLocal_StaysOnReceiver()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        var decl = new VariableDeclarationStatement(new SimpleType("Machine"), "other", new DefaultValueExpression(new SimpleType("Machine")));
        body.Statements.Add(decl);
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(new IdentifierExpression("other"), "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("other.__4__this", output);
        Assert.DoesNotContain("this.__4__this", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnAnnotatedConcreteTarget_UsesDeclaredInterface()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("System.Collections.IEnumerator"), "routine",
            new DefaultValueExpression(new SimpleType("System.Collections.IEnumerator"))));
        var target = new IdentifierExpression("routine");
        // A stale concrete annotation must not hide the interface-typed local declaration.
        using (var pe = new PEFile(typeof(GenericPointerList<>).Assembly.Location))
        {
            var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
            var compilation = new DecompilerTypeSystem(pe, resolver);
            target.AddAnnotation(new ResolveResult(
                compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericHolder<>))));
        }
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(target, "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("this.__4__this", output);
        Assert.DoesNotContain("routine.__4__this", output);
    }

    [Fact]
    public void RepairErasedGenericInference_CastsIntrinsicArgumentToGenericCastArgument()
    {
        var itemType = new SimpleType("Item");
        var poolType = CollectionType("Pool", itemType);
        var receiver = new CastExpression(poolType, new IdentifierExpression("pool"));
        var intrinsic = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), "Asm"),
            new PrimitiveExpression("*(V_36 + 0x0)"));
        var erased = new CastExpression(new PrimitiveType("object"), intrinsic);
        var call = Invoke("Recycle", receiver, erased);

        var tree = Tree(new ExpressionStatement(call));
        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Item>", output);
        Assert.Contains("Asm(\"*(V_36 + 0x0)\"))", output);
        Assert.DoesNotContain("(object)Helper.Asm", output);
    }

    [Fact]
    public void RepairErasedGenericInference_HandlesErasedObjectTypeArgument()
    {
        var itemType = new SimpleType("Item");
        var poolType = CollectionType("Pool", itemType);
        var receiver = new CastExpression(poolType, new IdentifierExpression("pool"));
        var intrinsic = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), "Asm"),
            new PrimitiveExpression("*(V_36 + 0x0)"));
        var erased = new CastExpression(new PrimitiveType("object"), intrinsic);
        var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Recycle");
        target.TypeArguments.Add(new PrimitiveType("object"));
        var call = new InvocationExpression(target, receiver, erased);

        var tree = Tree(new ExpressionStatement(call));
        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Item>", output);
        Assert.DoesNotContain("(object)Helper.Asm", output);
    }

    [Fact]
    public void ApplyLateCleanups_RetargetsInterfaceLocalToStateMachineType()
    {
        var tree = new SyntaxTree();
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Modifiers = Modifiers.Static };
        var body = new BlockStatement();
        var castType = new SimpleType("RoutineHolder");
        var declaredType = new SimpleType("System.Collections.IEnumerator");
        var init = new InvocationExpression(
            new MemberReferenceExpression(new ParenthesizedExpression(new CastExpression(castType, new IdentifierExpression("obj"))), "MakeRoutine"));
        var decl = new VariableDeclarationStatement(declaredType, "routine", init);
        body.Statements.Add(decl);
        body.Statements.Add(new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("routine"), "__4__this")));
        body.Statements.Add(new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("routine"), "format")));
        method.Body = body;
        target.Members.Add(method);
        tree.Members.Add(target);

        using var pe = new PEFile(typeof(GenericHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(RoutineHolder));
        var enumeratorDef = compilation.FindType(new FullTypeName("System.Collections.IEnumerator"));
        castType.AddAnnotation(new TypeResolveResult(holderDef));
        declaredType.AddAnnotation(new TypeResolveResult(enumeratorDef));

        CompileFixups.ApplyLateCleanups(tree, compilation);

        var output = Render(tree);
        Assert.Contains("_MakeRoutine_d__0", output);
        Assert.DoesNotContain("System.Collections.IEnumerator routine", output);
        Assert.Contains("routine.__4__this", output);
        Assert.Contains("routine.format", output);
    }

    [Fact]
    public void UnwrapObjectCastsInRelationalComparisons_RemovesBoxingCast()
    {
        var left = new CastExpression(new PrimitiveType("object"), new IdentifierExpression("distance"));
        var right = new IdentifierExpression("range");
        var condition = new BinaryOperatorExpression(left, BinaryOperatorType.LessThanOrEqual, right);
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"),
            AssignmentOperatorType.Assign, new PrimitiveExpression(1))));
        var tree = Tree(new IfElseStatement { Condition = condition, TrueStatement = body });

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("if (distance <= range)", output);
        Assert.DoesNotContain("(object)distance", output);
    }

    [Fact]
    public void FixNumericReferenceCasts_ReinterpretsErasedAsOnNumericEscape()
    {
        var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType("double"));
        var reinterp = new InvocationExpression(target,
            Invoke("Asm", new PrimitiveExpression("*(V_36 + 0x20)")));
        var asExpr = new AsExpression(reinterp, new SimpleType("IObjPooled"));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
            AssignmentOperatorType.Assign, asExpr)));

        CompileFixups.FixNumericReferenceCasts(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<IObjPooled>", output);
        Assert.Contains("Reinterpret<double>(Helper.Asm", output);
        Assert.DoesNotContain(" as IObjPooled", output);
    }

    [Fact]
    public void RetargetUnboundParameterCasts_KeepsResolvedCastTypeAndRetargetsLeakedTypeParameter()
    {
        using var pe = new PEFile(typeof(GenericHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var plainResult = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(PlainResult));
        var holderTd = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericHolder<>));
        var leakedParam = holderTd.TypeParameters[0];

        // A real cast type (`(PlainResult)value`) assigned to an object slot must keep its cast.
        var realCastType = new SimpleType(nameof(PlainResult));
        realCastType.AddAnnotation(new TypeResolveResult(plainResult));
        var target = new IdentifierExpression("target");
        target.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var realAssign = new AssignmentExpression(target,
            new CastExpression(realCastType, new IdentifierExpression("value")));

        // A cast to a shared generic body's type parameter that the enclosing declaration does not
        // declare (a closed instantiation) is retargeted to the assignment target's type.
        var leakedCastType = new SimpleType("TLeak");
        leakedCastType.AddAnnotation(new TypeResolveResult(leakedParam));
        var slot = new IdentifierExpression("slot");
        slot.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Int32)));
        var leakedAssign = new AssignmentExpression(slot,
            new CastExpression(leakedCastType, new PrimitiveExpression(0)));

        var tree = Tree(
            new ExpressionStatement(realAssign),
            new ExpressionStatement(leakedAssign));

        CompileFixups.RetargetUnboundParameterCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("target = (PlainResult)value;", output);
        Assert.Contains("slot = (int)0;", output);
        Assert.DoesNotContain("TLeak", output);
    }

    [Fact]
    public void CastsNarrowIntegralAssignmentsFromLongValues()
    {
        var callNative = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("indirect@FF"));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "num", new PrimitiveExpression(0)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "total", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "wide", new PrimitiveExpression(0L)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new PrimitiveExpression(0L))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new PrimitiveExpression(5245157857653001032L))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new IdentifierExpression("total"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, callNative)));

        ErasedCollectionRepairs.CastNarrowIntegralAssignments(tree);

        var output = Render(tree);
        Assert.Contains("num = (int)0L;", output);
        Assert.Contains("num = unchecked((int)5245157857653001032L);", output);
        Assert.Contains("num = (int)total;", output);
        Assert.Contains("num = (int)NativeIntrinsics.CallNative(\"indirect@FF\");", output);
        Assert.Contains("long wide = 0L;", output);
        Assert.DoesNotContain("long wide = (int)", output);
    }

    [Fact]
    public void CastsNarrowIntegralAssignmentEvenWhenTheLeftNodeCarriesAStaleWideAnnotation()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var int64 = compilation.FindType(KnownTypeCode.Int64);
        var left = new IdentifierExpression("staleNum");
        left.AddAnnotation(new ResolveResult(int64));
        var assign = new AssignmentExpression(left,
            AssignmentOperatorType.Assign, new PrimitiveExpression(1L));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "staleNum", new PrimitiveExpression(0)),
            new ExpressionStatement(assign));

        ErasedCollectionRepairs.CastNarrowIntegralAssignments(tree);

        Assert.Contains("staleNum = (int)1L;", Render(tree));
    }

    [Fact]
    public void CastsDictionaryMembersOnErasedObjectReceiversFromSurroundingCollectionCast()
    {
        var values = new MemberReferenceExpression(new IdentifierExpression("obj"), "Values");
        var erased = new CastExpression(new PrimitiveType("object"), values);
        var keyCollectionCast = new CastExpression(KeyCollectionType(), erased);
        var count = new MemberReferenceExpression(keyCollectionCast, "Count");
        var keys = new MemberReferenceExpression(new IdentifierExpression("other"), "Keys");
        var otherErased = new CastExpression(new PrimitiveType("object"), keys);
        var otherCast = new CastExpression(KeyCollectionType(), otherErased);
        var plain = new MemberReferenceExpression(new IdentifierExpression("plain"), "Values");
        var nested = new MemberReferenceExpression(new IdentifierExpression("nested"), "Values");
        var unrelatedCast = new CastExpression(KeyCollectionType(),
            new InvocationExpression(new IdentifierExpression("Wrap"), nested));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "other", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "plain", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "nested", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, count)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, otherCast)),
            new ExpressionStatement(unrelatedCast),
            new ExpressionStatement(plain));

        ErasedCollectionRepairs.FixErasedDictionaryMemberAccess(tree);

        var output = Render(tree);
        Assert.True(output.Contains("((Dictionary<string, object>)obj).Values"), output);
        Assert.Contains("((Dictionary<string, object>)other).Keys", output);
        Assert.Contains("plain.Values;", output);
        Assert.Contains("(Dictionary<string, object>.KeyCollection)Wrap(nested.Values)", output);
        Assert.DoesNotContain("((Dictionary<string, object>)nested)", output);
        Assert.DoesNotContain("((Dictionary<string, object>)plain)", output);
    }

    [Fact]
    public void ApplyEarlyRepairsDictionaryMembersAndCollectionMismatchesTogether()
    {
        var values = new MemberReferenceExpression(new IdentifierExpression("obj"), "Values");
        var erased = new CastExpression(new PrimitiveType("object"), values);
        var keyCollectionCast = new CastExpression(KeyCollectionType(), erased);
        var count = new MemberReferenceExpression(keyCollectionCast, "Count");
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("List", new PrimitiveType("object")), "list2", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, count)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))));

        ErasedCollectionRepairs.ApplyEarly(tree);

        var output = Render(tree);
        Assert.Contains("((Dictionary<string, object>)obj).Values", output);
        Assert.Contains("list2 = (List<object>)((object)dictionary2);", output);
    }

    [Fact]
    public void CastsIncompatibleCollectionAssignmentsReturnsAndInitializersThroughObject()
    {
        var tree = Tree(
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("List", new PrimitiveType("object")), "list2", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "plain", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("list2"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("plain"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))),
            new ReturnStatement(new IdentifierExpression("dictionary2")));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.ReturnType = CollectionType("List", new PrimitiveType("object"));

        ErasedCollectionRepairs.CastIncompatibleCollectionMismatches(tree);

        var output = Render(tree);
        Assert.Contains("list2 = (List<object>)((object)dictionary2);", output);
        Assert.Contains("return (List<object>)((object)dictionary2);", output);
        Assert.Contains("list2 = list2;", output);
        Assert.Contains("plain = dictionary2;", output);
    }

    [Fact]
    public void CastIncompatibleCollectionMismatchesLeavesLambdaReturnAlone()
    {
        var lambda = new LambdaExpression
        {
            Body = new BlockStatement
            {
                new ReturnStatement(new IdentifierExpression("dictionary2")),
            },
        };
        var tree = Tree(
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("callback"),
                AssignmentOperatorType.Assign, lambda)));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.ReturnType = CollectionType("List", new PrimitiveType("object"));

        ErasedCollectionRepairs.CastIncompatibleCollectionMismatches(tree);

        var output = Render(tree);
        Assert.Contains("return dictionary2;", output);
        Assert.DoesNotContain("(List<object>)((object)dictionary2)", output);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesPrimitiveAndGenericTypeArguments()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var primitive = CompileFixups.TypeFromPrinted(new PrimitiveType("int"), compilation, "");
        Assert.NotNull(primitive);
        Assert.True(primitive!.IsKnownType(KnownTypeCode.Int32));

        var listAst = CollectionType("List", new PrimitiveType("int"));
        var tree = Tree(new VariableDeclarationStatement(listAst, "items", new NullReferenceExpression()));
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));
        var resolved = CompileFixups.TypeFromPrinted(listAst, compilation, "");
        Assert.IsType<ParameterizedType>(resolved);
        Assert.True(((ParameterizedType)resolved!).TypeArguments.Single().IsKnownType(KnownTypeCode.Int32));
    }

    [Fact]
    public void RepairErasedArguments_NamedContainerInfersGenericArgumentsAndDropsErasedWrappers()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var insert = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.TryInsert)).Single();
        var stringType = compilation.FindType(KnownTypeCode.String);
        var sbDef = compilation.FindType(new FullTypeName("System.Text.StringBuilder")).GetDefinition()!;
        var dictDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "Dictionary", 2)).GetDefinition()!;
        var dictType = new ParameterizedType(dictDef, [stringType, sbDef]);

        var dictId = new IdentifierExpression("dict");
        dictId.AddAnnotation(new ResolveResult(dictType));
        var keyId = new IdentifierExpression("key");
        keyId.AddAnnotation(new ResolveResult(stringType));
        var valueId = new IdentifierExpression("value");
        valueId.AddAnnotation(new ResolveResult(sbDef));
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("ErasedArgumentsFixture")), "TryInsert");
        target.AddAnnotation(new MemberResolveResult(null, insert));
        var call = new InvocationExpression(target,
            Named("dict", dictId),
            Named("key", new CastExpression(new PrimitiveType("object"), keyId)),
            Named("value", new CastExpression(new PrimitiveType("object"), valueId)),
            Named("behavior", new PrimitiveExpression(false)));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("TryInsert(", output);
        Assert.DoesNotContain("(object)key", output);
        Assert.DoesNotContain("(object)value", output);
        Assert.Contains("key:", output);
        Assert.Contains("value:", output);
    }

    [Fact]
    public void RepairErasedArguments_ResolvesPointerFieldReceiverAndCastsErasedArgument()
    {
        using var pe = new PEFile(typeof(ErasedPointerFieldFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType(nameof(ErasedPointerFieldFixture)), "holder", new NullReferenceExpression()),
                new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)),
                new ExpressionStatement(new InvocationExpression(
                    new PointerReferenceExpression
                    {
                        Target = new MemberReferenceExpression(new IdentifierExpression("holder"), "items"),
                        MemberName = "Add",
                    },
                    new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")))),
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("items->Add(", output);
        Assert.DoesNotContain("(object)value", output);
    }

    [Fact]
    public void RepairErasedArguments_AlignsSharedUnsafeAsTypeArgumentsOnReceiver()
    {
        AstType Generic(string name, params AstType[] args) => CollectionType(name, args);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(Generic("NativeMap", new PrimitiveType("int"), new PrimitiveType("long")));
        asTarget.TypeArguments.Add(Generic("SharedMap", new PrimitiveType("int"), new PrimitiveType("int")));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("ptr")));
        var call = new InvocationExpression(new MemberReferenceExpression(asInvocation, "Add"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("key")));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree);

        var output = Render(tree);
        Assert.Contains("Unsafe.As<NativeMap<int, long>, SharedMap<int, long>>", output);
        Assert.DoesNotContain("SharedMap<int, int>", output);
        Assert.DoesNotContain("(object)key", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsNonReceiverUnsafeAsAlone()
    {
        AstType Generic(string name, params AstType[] args) => CollectionType(name, args);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(Generic("NativeMap", new PrimitiveType("int"), new PrimitiveType("long")));
        asTarget.TypeArguments.Add(Generic("SharedMap", new PrimitiveType("int"), new PrimitiveType("int")));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("ptr")));
        var tree = Tree(new VariableDeclarationStatement(new SimpleType("var"), "map", asInvocation));

        CompileFixups.RepairErasedArguments(tree);

        Assert.Contains("Unsafe.As<NativeMap<int, long>, SharedMap<int, int>>", Render(tree));
    }

    [Fact]
    public void RepairErasedArguments_RetargetsObjectOutLocalFromMethodParameter()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var tryGet = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.TryGet)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("ErasedArgumentsFixture")), "TryGet");
        target.AddAnnotation(new MemberResolveResult(null, tryGet));
        var call = new InvocationExpression(target,
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("key")),
            new DirectionExpression(FieldDirection.Out, new IdentifierExpression("item")));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "item",
                new CastExpression(new PrimitiveType("object"), new NullReferenceExpression())),
            new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("int item = default(int);", output);
        Assert.Contains("out item", output);
        Assert.DoesNotContain("object item", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsCompatibleCastArgumentForInferredParameter()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var setup = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Setup)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(nameof(ErasedArgumentsFixture))), "Setup");
        target.AddAnnotation(new MemberResolveResult(null, setup));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var items = new IdentifierExpression("items");
        items.AddAnnotation(new ResolveResult(new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.String)])));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var actionDef = compilation.FindType(new TopLevelTypeName("System", "Action", 1)).GetDefinition()!;
        var callbackId = new IdentifierExpression("callback");
        callbackId.AddAnnotation(new ResolveResult(new ParameterizedType(actionDef, [stringType])));
        var callback = new CastExpression(new SimpleType("Action", new PrimitiveType("object")), callbackId);
        var call = new InvocationExpression(target, items, callback);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("(Action<object>)callback", output);
        Assert.DoesNotContain("(Action<string>)callback", output);
    }

    [Fact]
    public void RepairErasedArguments_RetargetsErasedPoolCastFromCompanionInference()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var recycle = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Recycle)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(nameof(ErasedArgumentsFixture))), "Recycle");
        target.AddAnnotation(new MemberResolveResult(null, recycle));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var stringList = new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.String)]);
        var poolId = new IdentifierExpression("pool_");
        poolId.AddAnnotation(new ResolveResult(new ParameterizedType(listDef, [stringList])));
        var pool = new CastExpression(new SimpleType("List", new SimpleType("List", new PrimitiveType("object"))), poolId);
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(stringList));
        var call = new InvocationExpression(target, pool, value);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("List<string>>)pool_", output);
    }

    private static AstType CollectionType(string name, params AstType[] arguments)
    {
        var type = new SimpleType(name);
        foreach (var argument in arguments) type.TypeArguments.Add(argument);
        return type;
    }

    private static AstType KeyCollectionType()
    {
        var dictionary = new SimpleType("Dictionary");
        dictionary.TypeArguments.Add(new PrimitiveType("string"));
        dictionary.TypeArguments.Add(new PrimitiveType("object"));
        return new MemberType { Target = dictionary, MemberName = "KeyCollection" };
    }

    private sealed class GenericHolder<T>
    {
    }

    private sealed class GenericPointerList<T>
    {
        public void Add(T value) { }
    }

    private static class ErasedArgumentsFixture
    {
        public static void TryInsert<K, V>(Dictionary<K, V> dict, K key, V value, bool behavior) where K : notnull { }
        public static bool TryGet(int key, out int value) { value = 0; return true; }
        public static bool Setup<T>(List<T> items, Action<T> callback) => true;
        public static void Recycle<T>(List<T> pool, T value) { }
    }

    private sealed class FactoryHolder
    {
        public PlainResult GetSetting(int id) => new PlainResult();
        public System.Collections.IEnumerator MakeEnumerator(int id) => null!;
    }

    private sealed class PlainResult
    {
        public int id { get; set; }
    }

    private sealed class RoutineHolder
    {
        public System.Collections.IEnumerator MakeRoutine() => null!;
        private sealed class _MakeRoutine_d__0 : System.Collections.IEnumerator
        {
            public RoutineHolder __4__this = null!;
            public string format = null!;
            public object Current => null!;
            public bool MoveNext() => false;
            public void Reset() { }
        }
    }

    private sealed class DelegateCtorHolder
    {
        public DelegateCtorHolder(Action callback) { }
        public DelegateCtorHolder(Action<int> callback) { }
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

internal sealed class ErasedPointerFieldFixture
{
    public List<int> items = null!;
}
