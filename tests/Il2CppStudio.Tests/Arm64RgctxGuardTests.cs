using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Generic-context guard identity leg: only whole-pointer equality
/// tests elide as initialisation guards. Ordering and sign tests on
/// the context pointer would be real values and decline.
/// </summary>
public sealed class Arm64RgctxGuardTests
{
    [Fact]
    public void OnlyEqualityConditionsAreGuards()
    {
        Assert.True(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.EQ));
        Assert.True(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.NE));
        Assert.False(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.LT));
        Assert.False(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.GE));
        Assert.False(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.MI));
        Assert.False(Arm64BlockTranslator.IsRgctxGuardCondition(Arm64ConditionalKind.PL));
    }
}
