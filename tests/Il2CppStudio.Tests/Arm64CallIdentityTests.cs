using System.Buffers.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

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
    [InlineData("il2cpp_object_new", RuntimeHelperKind.ObjectNew)]
    public void ExportNameProvesIdentityKind(string name, RuntimeHelperKind expected) =>
        Assert.Equal(expected,
            Arm64BlockTranslator.NamedIdentityKind(name, RuntimeHelperKind.Unknown));

    [Theory]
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
            Arm64BlockTranslator.NamedIdentityKind(null, RuntimeHelperKind.ArrayNew));

    [Theory]
    // Untyped integer lane under an enum/int descriptor, typed
    // underlying lane, narrow boolean lane in a register-width slot.
    [InlineData(ValueKind.I4, 4, ValueKind.I4, null, false, true)]
    [InlineData(ValueKind.I4, 4, ValueKind.I4, 4, false, true)]
    [InlineData(ValueKind.I4, 1, ValueKind.I4, 4, false, true)]
    [InlineData(ValueKind.I8, 8, ValueKind.I8, null, false, true)]
    [InlineData(ValueKind.R8, 8, ValueKind.R8, null, false, true)]
    // Reference field lane of a lane-built struct.
    [InlineData(ValueKind.Ref, 8, ValueKind.Ref, 8, true, true)]
    // Struct lane of exactly the field size.
    [InlineData(ValueKind.Struct, 16, ValueKind.Struct, 16, false, true)]
    // Width and kind mismatches decline.
    [InlineData(ValueKind.I8, 8, ValueKind.I4, 4, false, false)]
    [InlineData(ValueKind.I4, 4, ValueKind.I8, 8, false, false)]
    [InlineData(ValueKind.R4, 4, ValueKind.R8, 8, false, false)]
    [InlineData(ValueKind.I4, 4, ValueKind.Ref, 8, true, false)]
    [InlineData(ValueKind.Ref, 8, ValueKind.I8, 8, false, false)]
    [InlineData(ValueKind.Struct, 16, ValueKind.Struct, 8, false, false)]
    [InlineData(ValueKind.Struct, 16, ValueKind.I8, null, false, false)]
    public void MarkerBoxLaneCompatibility(ValueKind targetKind, int targetSize,
        ValueKind laneKind, int? laneTypeSize, bool laneIsReference, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.MarkerBoxLaneCompatible(
            targetKind, targetSize, laneKind, laneTypeSize, laneIsReference));

    [Fact]
    public void MethodPointerCallRequiresAgreeingMethodInfo()
    {
        var pointer = new MarkerExpr(MarkerKind.MethodPointer, 7, "ptr",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 7));
        var agreeing = new MarkerExpr(MarkerKind.MethodInfo, 7, "info",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 7));
        var otherSpec = new MarkerExpr(MarkerKind.MethodInfo, 8, "info",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 8));
        var otherKind = new MarkerExpr(MarkerKind.MethodInfo, 7, "info",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, 7));
        Assert.True(Arm64BlockTranslator.MethodPointerAgrees(pointer, agreeing));
        Assert.False(Arm64BlockTranslator.MethodPointerAgrees(pointer, otherSpec));
        Assert.False(Arm64BlockTranslator.MethodPointerAgrees(pointer, otherKind));
        Assert.False(Arm64BlockTranslator.MethodPointerAgrees(pointer, null));
        Assert.False(Arm64BlockTranslator.MethodPointerAgrees(agreeing, agreeing));
    }

    [Theory]
    // A method descriptor in a native-width parameter is a
    // function pointer; type/field descriptors in their handle
    // parameters are tokens. Every other pairing declines.
    [InlineData(MarkerKind.MethodInfo, ValueKind.Native, "System.IntPtr", true, true)]
    [InlineData(MarkerKind.MethodInfo, ValueKind.Native, "System.IntPtr", false, false)]
    [InlineData(MarkerKind.MethodInfo, ValueKind.Ref, "System.Object", true, false)]
    [InlineData(MarkerKind.MethodPointer, ValueKind.Native, "System.IntPtr", true, false)]
    [InlineData(MarkerKind.TypeInfo, ValueKind.Native, "System.IntPtr", true, false)]
    [InlineData(MarkerKind.Il2CppType, ValueKind.Struct, "System.RuntimeTypeHandle", true, true)]
    [InlineData(MarkerKind.Il2CppType, ValueKind.Native, "System.IntPtr", true, false)]
    [InlineData(MarkerKind.FieldInfo, ValueKind.Struct, "System.RuntimeFieldHandle", true, true)]
    [InlineData(MarkerKind.FieldInfo, ValueKind.Struct, "System.RuntimeTypeHandle", true, false)]
    public void MarkerParameterFormProof(MarkerKind marker, ValueKind parameterKind,
        string parameterFullName, bool descriptorResolves, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.MarkerParamFormProven(
            marker, parameterKind, parameterFullName, descriptorResolves));

    [Theory]
    // Whole-value load returned exactly: size and register class
    // match the return type, directly or by one move, epilogue
    // then return.
    [InlineData(ValueKind.I4, 4, 4, false, true, false, true, true)]
    [InlineData(ValueKind.I4, 1, 1, false, false, true, true, true)]
    [InlineData(ValueKind.I4, 2, 2, false, true, false, true, true)]
    [InlineData(ValueKind.I8, 8, 8, false, true, false, true, true)]
    [InlineData(ValueKind.R4, 4, 4, true, true, false, true, true)]
    [InlineData(ValueKind.R8, 8, 8, true, false, true, true, true)]
    // Partial or wider load, kind mismatch, no return reach, or
    // a non-epilogue consumer declines.
    [InlineData(ValueKind.I4, 4, 1, false, true, false, true, false)]
    [InlineData(ValueKind.I4, 1, 4, false, true, false, true, false)]
    [InlineData(ValueKind.R4, 4, 4, false, true, false, true, false)]
    [InlineData(ValueKind.I4, 4, 4, true, true, false, true, false)]
    [InlineData(ValueKind.Ref, 8, 8, false, true, false, true, false)]
    [InlineData(ValueKind.I4, 4, 4, false, false, false, true, false)]
    [InlineData(ValueKind.I4, 4, 4, false, true, false, false, false)]
    public void UnboxReturnLoadProof(ValueKind returnKind, int returnSize,
        int loadSize, bool floatLoad, bool dstIsReturn, bool movToReturn,
        bool retAfterEpilogue, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.UnboxReturnLoadProven(
            returnKind, returnSize, loadSize, floatLoad, dstIsReturn,
            movToReturn, retAfterEpilogue));

    [Theory]
    [InlineData(true, false, false, true)]
    [InlineData(true, true, false, false)]
    [InlineData(true, false, true, false)]
    [InlineData(false, false, false, false)]
    public void FloatReturnProof(bool v0ScalarRead, bool x0ReadFirst,
        bool packedRead, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.FloatReturnProven(
            v0ScalarRead, x0ReadFirst, packedRead));

    [Theory]
    // Whole-value load passed as a parameter of the same size
    // and kind proves the boxed type through the call argument.
    [InlineData(ValueKind.I4, 4, 4, false, true)]
    [InlineData(ValueKind.I4, 1, 1, false, true)]
    [InlineData(ValueKind.I8, 8, 8, false, true)]
    [InlineData(ValueKind.R4, 4, 4, true, true)]
    [InlineData(ValueKind.R8, 8, 8, true, true)]
    // Partial or wider load, or a kind mismatch, declines.
    [InlineData(ValueKind.I4, 4, 1, false, false)]
    [InlineData(ValueKind.I4, 1, 4, false, false)]
    [InlineData(ValueKind.R4, 4, 4, false, false)]
    [InlineData(ValueKind.I4, 4, 4, true, false)]
    [InlineData(ValueKind.Ref, 8, 8, false, false)]
    public void UnboxCallLoadProof(ValueKind paramKind, int paramSize,
        int loadSize, bool floatLoad, bool expected) =>
        Assert.Equal(expected, Arm64BlockTranslator.UnboxCallLoadProven(
            paramKind, paramSize, loadSize, floatLoad));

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

    [Fact]
    public void CallWrapperStubResolvesCallee()
    {
        // str x30, [sp, #-16]!; bl +0x40; ldr x30, [sp], #16; ret
        Assert.Equal(0x1044UL,
            RuntimeHelperAnchors.Arm64CallWrapperTarget(
                Words(0xF81F0FFE, 0x94000010, 0xF84107FE, 0xD65F03C0), 0x1000));
        // An argument move before the call is not the exact stub.
        Assert.Null(RuntimeHelperAnchors.Arm64CallWrapperTarget(
            Words(0xAA1F03E1, 0x94000010, 0xF84107FE, 0xD65F03C0), 0x1000));
        // A result fixup instead of the restore declines.
        Assert.Null(RuntimeHelperAnchors.Arm64CallWrapperTarget(
            Words(0xF81F0FFE, 0x94000010, 0x91000400, 0xD65F03C0), 0x1000));
        // A tail branch is the branch thunk's shape, not this one.
        Assert.Null(RuntimeHelperAnchors.Arm64CallWrapperTarget(
            Words(0xF81F0FFE, 0x14000010, 0xF84107FE, 0xD65F03C0), 0x1000));
    }

    [Fact]
    public void StringWrapperBodyShapeResolvesImplementation()
    {
        // mov w1, #1; b +0x40
        Assert.Equal(0x1044UL,
            Arm64BlockTranslator.StringWrapperImpl(Words(0x52800021, 0x14000010), 0x1000));
        // mov w1, #0 is a different boolean argument.
        Assert.Null(Arm64BlockTranslator.StringWrapperImpl(
            Words(0x52800001, 0x14000010), 0x1000));
        // mov w2, #1 sets a different argument register.
        Assert.Null(Arm64BlockTranslator.StringWrapperImpl(
            Words(0x52800022, 0x14000010), 0x1000));
        // A call keeps a return address: not a tail wrapper.
        Assert.Null(Arm64BlockTranslator.StringWrapperImpl(
            Words(0x52800021, 0x94000010), 0x1000));
    }
}
