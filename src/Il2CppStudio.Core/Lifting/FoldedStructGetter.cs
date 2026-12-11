using System.Buffers.Binary;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Recovers an MSVC struct getter whose native body only copies a static field to its return buffer.</summary>
internal static class FoldedStructGetter
{
    public static StaticFieldExpr? Resolve(NativeSymbolizer sym, RuntimeHelperMap helpers, CallEmitter emitter, ulong target)
    {
        const int length = 0x4A;
        var bytes = sym.Registration.Reader.SliceMemory(target, length).Span;
        if (bytes.Length != length) return null;

        // The metadata-init guard and load must refer to the same TypeInfo, and the guard must set the flag it tested.
        // Both copy lanes depend solely on static storage and the return buffer.
        ReadOnlySpan<byte> body = [
            0x40, 0x53, 0x48, 0x83, 0xEC, 0x20, 0x80, 0x3D, 0, 0, 0, 0, 0, 0x48, 0x8B, 0xD9,
            0x75, 0x13, 0x48, 0x8D, 0x0D, 0, 0, 0, 0, 0xE8, 0, 0, 0, 0, 0xC6, 0x05,
            0, 0, 0, 0, 1, 0x48, 0x8B, 0x05, 0, 0, 0, 0, 0x48, 0x8B, 0x90, 0, 0, 0, 0,
            0x8B, 0x42, 8, 0xF2, 0x0F, 0x10, 2, 0xF2, 0x0F, 0x11, 3, 0x89, 0x43, 8,
            0x48, 0x8B, 0xC3, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3];
        Span<byte> normalized = stackalloc byte[length];
        bytes.CopyTo(normalized);
        foreach (var offset in (ReadOnlySpan<int>)[0x08, 0x15, 0x1A, 0x20, 0x28, 0x2F])
            normalized.Slice(offset, sizeof(int)).Clear();
        if (!normalized.SequenceEqual(body)
            || BinaryPrimitives.ReadInt32LittleEndian(bytes[0x2F..]) != emitter.Mem.StaticFieldsOffset)
            return null;

        var typeInfo = RipAddress(bytes, target, 0x28, 0x2C);
        var init = RipAddress(bytes, target, 0x1A, 0x1E);
        if (typeInfo != RipAddress(bytes, target, 0x15, 0x19)
            || RipAddress(bytes, target, 0x08, 0x0D) != RipAddress(bytes, target, 0x20, 0x25)
            || helpers.KindOf(init) != RuntimeHelperKind.MetadataInit
            || !sym.TryGetUsage(typeInfo, out var usage) || usage.Kind != MetadataUsageKind.TypeInfo
            || emitter.Stubs.ToSig(emitter.Module, usage.Index) is not { } owner
            || emitter.Mem.FindStaticField(emitter.Mem.TypeDefOf(owner), 0, owner) is not { } field
            || emitter.Mem.FieldRef(field, owner) is not { } reference)
            return null;

        var type = emitter.Mem.FieldType(field, owner);
        return Expr.KindOf(type) == ValueKind.Struct && emitter.Mem.ValueSize(type) == 12
            ? new StaticFieldExpr(reference, type) : null;
    }

    private static ulong RipAddress(ReadOnlySpan<byte> bytes, ulong target, int displacement, int next) =>
        unchecked(target + (ulong)next + (ulong)BinaryPrimitives.ReadInt32LittleEndian(bytes[displacement..]));
}
