using System.Buffers.Binary;
using Il2CppStudio.Core.Lifting.Arm64;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic producer/call identity proofs only: the export-name to
/// helper-kind mapping (with name/kind disagreement declining) and
/// the ARM64 export-thunk decode that anchors an implementation to
/// its runtime-API name. Hand-encoded words, no real binaries.
/// </summary>
public sealed class Arm64CallIdentityTests
{
    [Theory]
    [InlineData("il2cpp_string_new", RuntimeHelperKind.StringNew)]
    [InlineData("il2cpp_string_new_wrapper", RuntimeHelperKind.StringNew)]
    [InlineData("il2cpp_string_new_len", RuntimeHelperKind.StringNewLength)]
    [InlineData("il2cpp_string_intern", RuntimeHelperKind.StringIntern)]
    [InlineData("il2cpp_type_get_object", RuntimeHelperKind.TypeObject)]
    [InlineData("il2cpp_class_from_type", RuntimeHelperKind.ClassFromType)]
    [InlineData("il2cpp_class_from_il2cpp_type", RuntimeHelperKind.ClassFromType)]
    [InlineData("il2cpp_monitor_enter", RuntimeHelperKind.MonitorEnter)]
    [InlineData("il2cpp_monitor_exit", RuntimeHelperKind.MonitorExit)]
    [InlineData("il2cpp_value_box", RuntimeHelperKind.Box)]
    public void ExportNameProvesIdentityKind(string name, RuntimeHelperKind expected) =>
        Assert.Equal(expected,
            Arm64BlockTranslator.NamedIdentityKind(name, RuntimeHelperKind.Unknown));

    [Theory]
    [InlineData("il2cpp_object_new")]
    [InlineData("il2cpp_array_new")]
    [InlineData("il2cpp_resolve_icall")]
    [InlineData("il2cpp_string_new_utf16")]
    [InlineData("memcpy")]
    [InlineData(null)]
    public void UnprovenNameDeclines(string? name) =>
        Assert.Equal(RuntimeHelperKind.Unknown,
            Arm64BlockTranslator.NamedIdentityKind(name, RuntimeHelperKind.Unknown));

    [Fact]
    public void AnchoredKindProvesIdentityWithoutName()
    {
        Assert.Equal(RuntimeHelperKind.StringNew,
            Arm64BlockTranslator.NamedIdentityKind(null, RuntimeHelperKind.StringNew));
        Assert.Equal(RuntimeHelperKind.TypeObject,
            Arm64BlockTranslator.NamedIdentityKind("other_export", RuntimeHelperKind.TypeObject));
    }

    [Fact]
    public void NameKindDisagreementDeclines()
    {
        Assert.Equal(RuntimeHelperKind.Unknown,
            Arm64BlockTranslator.NamedIdentityKind("il2cpp_string_new", RuntimeHelperKind.TypeObject));
        Assert.Equal(RuntimeHelperKind.Unknown,
            Arm64BlockTranslator.NamedIdentityKind("il2cpp_type_get_object", RuntimeHelperKind.StringNew));
    }

    [Fact]
    public void KindWithoutProvenEmissionDeclines() =>
        Assert.Equal(RuntimeHelperKind.Unknown,
            Arm64BlockTranslator.NamedIdentityKind(null, RuntimeHelperKind.ObjectNew));

    private static byte[] Words(params uint[] words)
    {
        var bytes = new byte[words.Length * 4];
        for (var i = 0; i < words.Length; i++)
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4, 4), words[i]);
        return bytes;
    }

    [Fact]
    public void BranchThunkResolvesForwardAndBackward()
    {
        // b +0x40
        Assert.Equal(0x1040UL,
            RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0x14000010), 0x1000));
        // b -8
        Assert.Equal(0x0FF8UL,
            RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0x17FFFFFE), 0x1000));
        // nop; b +0x3C from the branch word
        Assert.Equal(0x1040UL,
            RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0xD503201F, 0x1400000F), 0x1000));
    }

    [Fact]
    public void NonThunkWordsDecline()
    {
        // bl +0x40 keeps a return address: a call, not a thunk.
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0x94000010), 0x1000));
        // ret
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0xD65F03C0), 0x1000));
        // b.eq +8
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0x54000040), 0x1000));
        // add x0, x0, #16 (adjustor) is not an identity thunk here.
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget(
            Words(0x910043E0, 0x14000010), 0x1000));
        // b to self proves nothing.
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget(Words(0x14000000), 0x1000));
        Assert.Null(RuntimeHelperAnchors.Arm64BranchThunkTarget([], 0x1000));
    }
}
