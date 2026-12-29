using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm32;
using Il2CppStudio.Core.Lifting.Arm64;
using Arm64Block = Il2CppStudio.Core.Lifting.Arm64.Arm64Block;

namespace Il2CppStudio.Tests;

public class ArmConditionTests
{
    private static readonly Expr Left = new ConstExpr(3, ValueKind.I4);
    private static readonly Expr Right = new ConstExpr(5, ValueKind.I4);
    // A non-constant operand: constant compares fold exactly, so
    // residue and sign-compare shapes need a value the flags alone
    // do not determine.
    private static readonly Expr Value = new BinaryExpr(
        CilOpCodes.Add, Left, new ConstExpr(0, ValueKind.I4), ValueKind.I4);

    [Theory]
    [InlineData(Arm64ConditionalKind.VS)]
    [InlineData(Arm64ConditionalKind.VC)]
    [InlineData(Arm64ConditionalKind.MI)]
    [InlineData(Arm64ConditionalKind.PL)]
    public void Arm64CompareOverflowAndSignConditionsAreExact(Arm64ConditionalKind cond)
    {
        // N is the sign bit of the wrapped difference and V its signed
        // overflow, both exact over the retained compare operands;
        // neither is the signed order.
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Value, Right, cond);

        Assert.IsType<CompareExpr>(expr);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.MI, Condition.Lt)]
    [InlineData(Arm64ConditionalKind.PL, Condition.Ge)]
    public void Arm64CompareAgainstZeroSignIsExact(Arm64ConditionalKind cond, Condition expected)
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Value,
            new ConstExpr(0, ValueKind.I4), cond));

        Assert.Equal(expected, expr.Condition);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS, 0)]
    [InlineData(Arm64ConditionalKind.VC, 1)]
    public void Arm64CompareAgainstZeroCannotOverflow(Arm64ConditionalKind cond, long expected)
    {
        var expr = Assert.IsType<ConstExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Left,
            new ConstExpr(0, ValueKind.I4), cond));

        Assert.Equal(expected, expr.Value);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.MI, 0)]
    [InlineData(Arm64ConditionalKind.PL, 1)]
    [InlineData(Arm64ConditionalKind.VS, 1)]
    [InlineData(Arm64ConditionalKind.VC, 0)]
    public void Arm64ConstantCompareFlagsAreExactAtOperandWidth(
        Arm64ConditionalKind cond, long expected)
    {
        // int.MinValue - 1 wraps positive: the signed order is less,
        // but the sign flag is clear and overflow is set.
        var expr = Assert.IsType<ConstExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare,
            new ConstExpr(int.MinValue, ValueKind.I4),
            new ConstExpr(1, ValueKind.I4), cond));

        Assert.Equal(expected, expr.Value);
    }

    [Fact]
    public void Arm64CompareSignReadsWrappedDifferenceNotOrder()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare,
            new BinaryExpr(CilOpCodes.Add, Left, new ConstExpr(0, ValueKind.I4), ValueKind.I4),
            Right, Arm64ConditionalKind.MI));

        Assert.Equal(Condition.Lt, expr.Condition);
        var diff = Assert.IsType<BinaryExpr>(expr.Left);
        Assert.Equal(CilCode.Sub, diff.Op.Code);
        Assert.Same(Right, diff.Right);
    }

    [Fact]
    public void Arm64CompareSignedOrderIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Left, Right, Arm64ConditionalKind.LT));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS)]
    [InlineData(Arm64ConditionalKind.VC)]
    [InlineData(Arm64ConditionalKind.HS)]
    [InlineData(Arm64ConditionalKind.LT)]
    [InlineData(Arm64ConditionalKind.GE)]
    public void Arm64ArithmeticResultCarryOverflowConditionsAreResidue(Arm64ConditionalKind cond)
    {
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultSignZero, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64ArithmeticResultSignIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultSignZero, Left, Right, Arm64ConditionalKind.MI));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS)]
    [InlineData(Arm64ConditionalKind.VC)]
    [InlineData(Arm64ConditionalKind.HS)]
    [InlineData(Arm64ConditionalKind.LO)]
    [InlineData(Arm64ConditionalKind.HI)]
    [InlineData(Arm64ConditionalKind.LS)]
    [InlineData(Arm64ConditionalKind.LT)]
    [InlineData(Arm64ConditionalKind.GE)]
    [InlineData(Arm64ConditionalKind.GT)]
    [InlineData(Arm64ConditionalKind.LE)]
    public void Arm64AddResultCarryOverflowConditionsAreExact(Arm64ConditionalKind cond)
    {
        var sum = new BinaryExpr(CilOpCodes.Add, Left, Right, ValueKind.I4);
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultSignZero, sum,
            new ConstExpr(0, ValueKind.I4), cond);

        Assert.IsNotType<NativeExpr>(expr);
    }

    [Theory]
    // mov w0,#1 ; cset w0,eq   -- consumes the incoming flags
    [InlineData(new uint[] { 0x52800020, 0x1A9F17E0 }, true)]
    // mov w0,#1 ; b.eq +8      -- conditional branch consumes
    [InlineData(new uint[] { 0x52800020, 0x54000040 }, true)]
    // cmp x11,x1 ; cset w0,eq  -- flag setter first, incoming flags dead
    [InlineData(new uint[] { 0xEB01017F, 0x1A9F17E0 }, false)]
    // bl +0 ; cset w0,eq       -- call clobbers the incoming flags
    [InlineData(new uint[] { 0x94000000, 0x1A9F17E0 }, false)]
    // mov w0,#1 ; ret          -- no consumer at all
    [InlineData(new uint[] { 0x52800020, 0xD65F03C0 }, false)]
    public void Arm64BlockFlagConsumerScan(uint[] words, bool expected)
    {
        var insns = words.Select((w, i) =>
            new Arm64Insn(0x1000UL + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();
        var block = new Arm64Block(0, 0x1000UL) { End = words.Length };

        Assert.Equal(expected,
            Arm64BlockTranslator.BlockConsumesInheritedFlags(insns, block));
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS, 0)]
    [InlineData(Arm64ConditionalKind.VC, 1)]
    [InlineData(Arm64ConditionalKind.HS, 0)]
    [InlineData(Arm64ConditionalKind.LO, 1)]
    public void Arm64LogicalResultClearsCarryAndOverflow(Arm64ConditionalKind cond, long expected)
    {
        var expr = Assert.IsType<ConstExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultLogical, Left, Right, cond));

        Assert.Equal(expected, expr.Value);
    }

    [Theory]
    // NZCV immediate bits are N=8, Z=4, C=2, V=1.
    [InlineData(4, Arm64ConditionalKind.EQ, true)]
    [InlineData(4, Arm64ConditionalKind.NE, false)]
    [InlineData(4, Arm64ConditionalKind.GE, true)]
    [InlineData(4, Arm64ConditionalKind.GT, false)]
    [InlineData(8, Arm64ConditionalKind.MI, true)]
    [InlineData(8, Arm64ConditionalKind.LT, true)]
    [InlineData(2, Arm64ConditionalKind.HS, true)]
    [InlineData(2, Arm64ConditionalKind.HI, true)]
    [InlineData(1, Arm64ConditionalKind.VS, true)]
    [InlineData(0, Arm64ConditionalKind.NE, true)]
    [InlineData(0, Arm64ConditionalKind.EQ, false)]
    public void Arm64NzcvImmediateConditions(int nzcv, Arm64ConditionalKind cond, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.NzcvCondition(nzcv, cond));

    [Fact]
    public void Arm64ConditionalCompareOrChainIsExact()
    {
        // cmp value,#2 ; ccmp value,#6,#4,ne ; cset eq
        // is value==2 || value==6: the immediate satisfies EQ, so
        // the result is !prior || inner.
        var prior = new CompareExpr(Condition.Ne, Value, new ConstExpr(2, ValueKind.I4));
        var expr = Assert.IsType<BinaryExpr>(Arm64BlockTranslator.ConditionalFlagCondition(
            prior, Arm64BlockTranslator.FlagKind.ConditionalCompare,
            Value, new ConstExpr(6, ValueKind.I4), 4, Arm64ConditionalKind.EQ));

        Assert.Equal(CilCode.Or, expr.Op.Code);
        var inner = Assert.IsType<CompareExpr>(expr.Right);
        Assert.Equal(Condition.Eq, inner.Condition);
    }

    [Fact]
    public void Arm64ConditionalCompareAndChainIsExact()
    {
        // The immediate does not satisfy NE, so the result is
        // prior && inner.
        var prior = new CompareExpr(Condition.Ne, Value, new ConstExpr(2, ValueKind.I4));
        var expr = Assert.IsType<BinaryExpr>(Arm64BlockTranslator.ConditionalFlagCondition(
            prior, Arm64BlockTranslator.FlagKind.ConditionalCompare,
            Value, new ConstExpr(6, ValueKind.I4), 4, Arm64ConditionalKind.NE));

        Assert.Equal(CilCode.And, expr.Op.Code);
        Assert.Same(prior, expr.Left);
    }

    [Fact]
    public void Arm64ConditionalCompareExactKlassOrChainIsExact()
    {
        // cmp klass, A; ccmp klass, B, #4, ne; b.eq is the inline
        // form of `obj is A || obj is B`: the prior retained is
        // klass != A as (obj as A) == null, the inner retained is
        // the isinst result, and the immediate (Z set) satisfies
        // equality, so equality is !prior || inner-pass.
        var module = new ModuleDefinition("Scratch.dll");
        var obj = new ConstExpr(0, ValueKind.Ref);
        var prior = new CompareExpr(Condition.Eq,
            new IsInstExpr(obj, module.CorLibTypeFactory.String),
            new ConstExpr(0, ValueKind.I4));
        var inner = new IsInstExpr(obj, module.CorLibTypeFactory.Object);
        var expr = Assert.IsType<BinaryExpr>(Arm64BlockTranslator.ConditionalFlagCondition(
            prior, Arm64BlockTranslator.FlagKind.ConditionalCompare,
            inner, new ConstExpr(0, ValueKind.I4), 4, Arm64ConditionalKind.EQ));

        Assert.Equal(CilCode.Or, expr.Op.Code);
        var innerTest = Assert.IsType<CompareExpr>(expr.Right);
        Assert.Equal(Condition.Ne, innerTest.Condition);
        Assert.Same(inner, innerTest.Left);

        // The not-equal consumer is prior && inner-fail: the
        // immediate does not satisfy it.
        var neExpr = Assert.IsType<BinaryExpr>(Arm64BlockTranslator.ConditionalFlagCondition(
            prior, Arm64BlockTranslator.FlagKind.ConditionalCompare,
            inner, new ConstExpr(0, ValueKind.I4), 4, Arm64ConditionalKind.NE));
        Assert.Equal(CilCode.And, neExpr.Op.Code);
        Assert.Equal(Condition.Eq,
            Assert.IsType<CompareExpr>(neExpr.Right).Condition);
    }

    [Fact]
    public void Arm64ConditionalCompareExactKlassOrderingIsResidue()
    {
        // Descriptor-address ordering is not determined by the type
        // test, so an ordering consumer stays visible residue.
        var module = new ModuleDefinition("Scratch.dll");
        var prior = new CompareExpr(Condition.Eq,
            new IsInstExpr(new ConstExpr(0, ValueKind.Ref),
                module.CorLibTypeFactory.String),
            new ConstExpr(0, ValueKind.I4));
        var expr = Arm64BlockTranslator.ConditionalFlagCondition(
            prior, Arm64BlockTranslator.FlagKind.ConditionalCompare,
            new IsInstExpr(new ConstExpr(0, ValueKind.Ref),
                module.CorLibTypeFactory.Object),
            new ConstExpr(0, ValueKind.I4), 0, Arm64ConditionalKind.GT);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64ConditionalCompareUnknownPriorIsResidue()
    {
        var expr = Arm64BlockTranslator.ConditionalFlagCondition(
            new NativeExpr("arm64_cond_ne", ValueKind.I4),
            Arm64BlockTranslator.FlagKind.ConditionalCompare,
            Value, Right, 4, Arm64ConditionalKind.EQ);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64UnknownFlagsAreResidueNotUnconditional()
    {
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Unknown, null, null, Arm64ConditionalKind.EQ);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64FloatOverflowConditionIsUnordered()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.FloatCompare,
            new FloatExpr(1.5, true), new FloatExpr(2.5, true), Arm64ConditionalKind.VS));

        Assert.Equal(Condition.Unordered, expr.Condition);
    }

    [Theory]
    [InlineData("vs")]
    [InlineData("vc")]
    [InlineData("mi")]
    [InlineData("pl")]
    public void Arm32CompareOverflowAndSignConditionsAreResidue(string cond)
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.Compare, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32CompareSignedOrderIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm32Lifter.Arm32Condition(
            Arm32Lifter.Arm32FlagKind.Compare, Left, Right, "lt"));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData("vs")]
    [InlineData("vc")]
    [InlineData("hs")]
    [InlineData("lt")]
    [InlineData("ge")]
    public void Arm32ResultCarryOverflowConditionsAreResidue(string cond)
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.ResultSignZero, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32UnknownFlagsAreResidueNotNotEqual()
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.Unknown, null, null, "ne");

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32FloatOverflowConditionIsUnordered()
    {
        var expr = Assert.IsType<CompareExpr>(Arm32Lifter.Arm32Condition(
            Arm32Lifter.Arm32FlagKind.FloatCompare,
            new FloatExpr(1.5, true), new FloatExpr(2.5, true), "vs"));

        Assert.Equal(Condition.Unordered, expr.Condition);
    }
}
