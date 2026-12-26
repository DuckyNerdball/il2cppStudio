using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Bounded struct copy identity legs: only the byte-copy names are
/// candidates, and the copied size must equal the proven struct size
/// exactly. A shorter copy is a partial field write and a longer one
/// overruns the place; both stay residue.
/// </summary>
public sealed class Arm64StructCopyTests
{
    [Fact]
    public void OnlyByteCopyNamesAreCandidates()
    {
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memcpy"));
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memmove"));
        Assert.True(Arm64BlockTranslator.IsStructCopyName("memset"));
        Assert.False(Arm64BlockTranslator.IsStructCopyName("memcmp"));
        Assert.False(Arm64BlockTranslator.IsStructCopyName("strcpy"));
    }

    [Fact]
    public void CopySizeMustEqualProvenStructSize()
    {
        Assert.True(Arm64BlockTranslator.IsExactStructCopySize(24, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(16, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(32, 24));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(0, 0));
        Assert.False(Arm64BlockTranslator.IsExactStructCopySize(-8, 24));
    }
}
