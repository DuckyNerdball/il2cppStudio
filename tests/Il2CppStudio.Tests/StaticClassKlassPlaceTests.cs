using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Static-class descriptor identity leg: only abstract+sealed types
/// have no instance, so only they prove a typed reference local is
/// holding the class descriptor. Abstract alone (a base class) and
/// sealed alone (a concrete leaf) both have instances and decline.
/// </summary>
public sealed class StaticClassKlassPlaceTests
{
    [Fact]
    public void OnlyAbstractSealedIsStaticClass()
    {
        Assert.True(MemoryResolver.IsStaticClassFlags(0x180));
        Assert.True(MemoryResolver.IsStaticClassFlags(0x181));
        Assert.False(MemoryResolver.IsStaticClassFlags(0x80));
        Assert.False(MemoryResolver.IsStaticClassFlags(0x100));
        Assert.False(MemoryResolver.IsStaticClassFlags(0));
    }
}
