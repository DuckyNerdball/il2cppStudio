using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

public class InlineCopyMatcherTests
{
    private static InlineCopyMatch Match(int methodIndex, string displayName, int specIndex = -1) =>
        new(0x1000, new NativeSymbol(0x2000, methodIndex, specIndex, displayName, null), 35);

    [Fact]
    public void ChoosesSameLengthOriginalsDeterministicallyRegardlessOfInputOrder()
    {
        var p1 = Match(10, "P1.System.Util.Util::gfxRs_Disable");
        var p2 = Match(20, "P2.System.Util.Util::gfxRs_Disable");

        var forward = InlineCopyMatcher.ChooseOriginal([p1, p2]);
        var reverse = InlineCopyMatcher.ChooseOriginal([p2, p1]);

        Assert.Equal("P1.System.Util.Util::gfxRs_Disable", forward.Original.DisplayName);
        Assert.Equal(forward, reverse);
    }

    [Fact]
    public void PrefersNonGenericOriginalBeforeNameLength()
    {
        var generic = Match(1, "A::Short", specIndex: 3);
        var nonGeneric = Match(2, "B::MuchLongerName");

        Assert.Equal(nonGeneric, InlineCopyMatcher.ChooseOriginal([generic, nonGeneric]));
    }

    [Fact]
    public void BreaksEqualNameTieByMethodIndex()
    {
        var later = Match(20, "Same::Name");
        var earlier = Match(10, "Same::Name");

        Assert.Equal(earlier, InlineCopyMatcher.ChooseOriginal([later, earlier]));
    }
}
