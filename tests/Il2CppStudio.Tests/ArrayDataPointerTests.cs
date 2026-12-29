using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic shapes for the array-data pointer fold: marshalling supplies
/// <c>array + ArrayDataOffset</c> (null-guarded) for an array parameter, and
/// an array-typed consumer must receive the array itself. Subarray offsets
/// and differently typed bases decline.
/// </summary>
public sealed class ArrayDataPointerTests
{
    private static (SzArrayTypeSignature Target, LocalExpr Array) ShortArray()
    {
        var module = new ModuleDefinition("Synthetic");
        var target = new SzArrayTypeSignature(module.CorLibTypeFactory.Int16);
        return (target, new LocalExpr(new CilLocalVariable(target)));
    }

    private static BinaryExpr DataPointer(Expr array, long offset) =>
        new(CilOpCodes.Add, array, new ConstExpr(offset, ValueKind.I8), ValueKind.I8);

    [Fact]
    public void ExactDataOffsetFoldsToArray()
    {
        var previous = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (target, array) = ShortArray();
            Assert.True(Expr.TryArrayDataBase(DataPointer(array, 0x20), target, out var baseExpr));
            Assert.Same(array, baseExpr);
        }
        finally { ArgumentLocations.Abi = previous; }
    }

    [Fact]
    public void NullGuardedDataPointerFoldsToArray()
    {
        var previous = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = new ModuleDefinition("Synthetic");
            var (target, array) = ShortArray();
            var select = new CondSelectExpr(
                new CompareExpr(Condition.Ne, array, new ConstExpr(0, ValueKind.I8)),
                DataPointer(array, 0x20),
                new ConstExpr(0, ValueKind.I8),
                module.CorLibTypeFactory.Int64);
            Assert.True(Expr.TryArrayDataBase(select, target, out var baseExpr));
            Assert.Same(array, baseExpr);
        }
        finally { ArgumentLocations.Abi = previous; }
    }

    [Fact]
    public void SubarrayOffsetDeclines()
    {
        var previous = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (target, array) = ShortArray();
            Assert.False(Expr.TryArrayDataBase(DataPointer(array, 0x28), target, out _));
        }
        finally { ArgumentLocations.Abi = previous; }
    }

    [Fact]
    public void DifferentlyTypedBaseDeclines()
    {
        var previous = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = new ModuleDefinition("Synthetic");
            var (target, _) = ShortArray();
            var intArray = new LocalExpr(new CilLocalVariable(
                new SzArrayTypeSignature(module.CorLibTypeFactory.Int32)));
            Assert.False(Expr.TryArrayDataBase(DataPointer(intArray, 0x20), target, out _));
        }
        finally { ArgumentLocations.Abi = previous; }
    }
}
