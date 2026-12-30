using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Struct values that travel by pointer (by-ref struct arguments, hidden return buffers). When a call needs a
/// struct at <c>&amp;stack[k]</c>, the slot becomes a typed local and the field values previously stored
/// piecewise into <c>[rsp+k+offset]</c> are materialized as <c>stfld</c>s into that local.
/// </summary>
public sealed class StructBinder(RegisterTracker regs, StructSlotTable slots, MemoryResolver mem)
{
    /// <summary>The struct value an argument pointer refers to, or a reinterpretation fallback.</summary>
    public Expr BindValue(EmitContext ctx, Expr pointer, TypeSignature structType)
    {
        switch (pointer)
        {
            case AddressExpr a:
                return a.Target;
            case StackAddrPlaceholder p:
                if (regs.GetSlot(p.Key) is { Type: { } wt } direct && SignatureComparer.Default.Equals(wt, structType))
                    return direct;
                // Whole-struct copy (e.g. movups/movdqa of a previous result): pass the source value directly.
                if (regs.GetSlot(p.Key) is StructChunkExpr { Offset: 0 } whole && whole.Size >= mem.ValueSize(structType)
                    && whole.Source.Type is { } st && SignatureComparer.Default.Equals(st, structType))
                    return whole.Source;
                if (WholeCopySource(p.Key, structType) is { } source) return source;
                return new LocalExpr(Materialize(ctx, p.Key, structType));
            case StructChunkExpr c when c.Offset == 0 && c.Size >= mem.ValueSize(structType):
                return c.Source;
            default:
                return pointer;
        }
    }

    // A native value-type receiver may be copied onto the stack field by field.
    // A field whose type depends on the erased class argument identifies the
    // concrete instantiation even when another field was spilled through a local.
    internal GenericInstanceTypeSignature? CopiedGenericOwner(long key, GenericInstanceTypeSignature shared)
    {
        if (!shared.IsValueType || !shared.TypeArguments.Any(t => t.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object))
            return null;
        var td = mem.TypeDefOf(shared);
        if (td < 0) return null;
        GenericInstanceTypeSignature? owner = null;
        foreach (var field in mem.FieldsOf(td, shared).Where(f => !f.IsStatic))
        {
            var slot = regs.GetSlot(key + field.Offset);
            var source = slot switch
            {
                FieldExpr copy when copy.Field.Name == mem.FieldRef(field, shared)?.Name && mem.FindFieldOffset(copy) == field.Offset => copy.Instance.Type,
                StructChunkExpr chunk when chunk.Offset == field.Offset => chunk.Source.Type,
                _ => null
            };
            if (source is not GenericInstanceTypeSignature concrete) continue;
            if (mem.TypeDefOf(concrete) != td || owner is not null && !SignatureComparer.Default.Equals(owner, concrete)) return null;
            if (!SignatureComparer.Default.Equals(mem.FieldType(field, concrete), mem.FieldType(field, shared))) owner = concrete;
        }
        if (owner is null || owner.TypeArguments.Count != shared.TypeArguments.Count || mem.ValueSize(owner) != mem.ValueSize(shared))
            return null;
        for (var i = 0; i < owner.TypeArguments.Count; i++)
            if (!SignatureComparer.Default.Equals(shared.TypeArguments[i], owner.TypeArguments[i])
                && (shared.TypeArguments[i].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
                    || Expr.KindOf(owner.TypeArguments[i]) != ValueKind.Ref)) return null;
        return owner;
    }

    /// <summary>
    /// When the slot was filled piecewise (8-byte chunks / single fields, including nested value-type fields)
    /// entirely from one struct value of the same type at the same offsets — the native form of a struct copy —
    /// returns that source value.
    /// </summary>
    private Expr? WholeCopySource(long key, TypeSignature structType)
    {
        var td = mem.TypeDefOf(structType);
        if (td < 0) return null;
        Expr? source = null;
        bool MatchLeaves(int curTd, TypeSignature curType, int baseOffset, int depth)
        {
            if (depth > 6) return false;
            var anyLeaf = false;
            foreach (var f in mem.FieldsOf(curTd, curType).Where(f => !f.IsStatic))
            {
                var ft = mem.FieldType(f, curType);
                var off = baseOffset + f.Offset;
                var fRef = mem.FieldRef(f, curType);
                // Direct whole-field/chunk match at this offset first.
                Expr? from = null;
                var slotDirect = regs.GetSlot(key + off);
                if (slotDirect is StructChunkExpr dc && dc.Offset == off && dc.Size >= Math.Max(1, mem.ValueSize(ft)))
                    from = dc.Source;
                else if (slotDirect is FieldExpr dfe && fRef is not null && dfe.Field.Name == fRef.Name)
                    from = UnwrapMatchingRoot(dfe, curType, baseOffset, structType);
                if (from is not null && from.Type is { } dft && SignatureComparer.Default.Equals(dft, structType))
                {
                    if (source is null) source = from;
                    else if (!SameValue(source, from)) return false;
                    anyLeaf = true;
                    continue;
                }
                if (slotDirect is null && Expr.KindOf(ft) == ValueKind.Struct && !mem.IsEnum(ft)
                    && mem.TypeDefOf(ft) is var subTd and >= 0)
                {
                    if (!MatchLeaves(subTd, ft, off, depth + 1)) return false;
                    anyLeaf = true;
                    continue;
                }
                for (var o = off; o >= 0 && o > off - 16 && from is null; o--)
                {
                    switch (regs.GetSlot(key + o))
                    {
                        case StructChunkExpr c when c.Offset == o && off < o + c.Size: from = c.Source; break;
                        case FieldExpr fe when o == off && fRef is not null && fe.Field.Name == fRef.Name:
                            from = UnwrapMatchingRoot(fe, curType, baseOffset, structType);
                            break;
                        case not null when o == off: return false;
                    }
                }
                if (from is null && Expr.KindOf(ft) == ValueKind.Struct && !mem.IsEnum(ft)
                    && mem.TypeDefOf(ft) is var nestedTd and >= 0)
                {
                    if (!MatchLeaves(nestedTd, ft, off, depth + 1)) return false;
                    anyLeaf = true;
                    continue;
                }
                if (from is null || from.Type is not { } ftSrc || !SignatureComparer.Default.Equals(ftSrc, structType))
                    return false;
                if (source is null) source = from;
                else if (!SameValue(source, from)) return false;
                anyLeaf = true;
            }
            return anyLeaf;
        }
        return MatchLeaves(td, structType, 0, 0) ? source : null;

        Expr? UnwrapMatchingRoot(FieldExpr fe, TypeSignature ownerType, int baseOffset, TypeSignature rootType)
        {
            var inst = fe.Instance;
            if (inst.Type is { } it && SignatureComparer.Default.Equals(it, rootType) && baseOffset == 0)
                return inst;
            while (inst is FieldExpr parentField)
            {
                if (parentField.Instance.Type is { } pit && SignatureComparer.Default.Equals(pit, rootType))
                    return parentField.Instance;
                inst = parentField.Instance;
            }
            return null;
        }
    }

    private static bool SameValue(Expr a, Expr b) =>
        ReferenceEquals(a, b) || a is LocalExpr la && b is LocalExpr lb && la.Local == lb.Local;

    /// <summary>The address an argument pointer denotes, as an lvalue address expression when possible.</summary>
    public Expr BindAddress(EmitContext ctx, Expr pointer, TypeSignature structType) => pointer switch
    {
        StackAddrPlaceholder p when !slots.TryFind(p.Key, out _, out _)
            && regs.GetSlot(p.Key) is ArgExpr arg
            && SignatureComparer.Default.Equals(arg.Type, structType) => new AddressExpr(arg),
        StackAddrPlaceholder p => new AddressExpr(new LocalExpr(Materialize(ctx, p.Key, structType, isMutableLvalue: true))),
        // A receiver / by-reference pointer into an array's data is the
        // element address (ldelema), not a reinterpreted integer.
        _ => mem.ResolveArrayElementAddress(pointer, structType) ?? pointer,
    };

    /// <summary>Creates (or reuses) the struct local for a stack slot and copies pending scalar stores into it.</summary>
    public AsmResolver.DotNet.Code.Cil.CilLocalVariable Materialize(EmitContext ctx, long key, TypeSignature structType, bool isMutableLvalue = false)
    {
        // A struct local still bound to the slot (no store hit it since) is the slot's current value: reuse it, so an
        // `out` argument and later reads of the same stack struct refer to one variable.
        if (slots.TryFind(key, out var existing, out var at) && at == 0 && SignatureComparer.Default.Equals(existing.VariableType, structType))
            return existing;
        var local = slots.GetOrCreate(key, structType, mem.ValueSize(structType), isMutableLvalue);
        if (regs.GetSlot(key) is { Type: { } pt } whole && SignatureComparer.Default.Equals(pt, structType))
        {
            whole.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            return local;
        }
        if (Expr.KindOf(structType) != ValueKind.Struct)
        {
            if (regs.GetSlot(key) is { } initVal && initVal is not ConstExpr { Value: 0 })
            {
                Expr.EmitAs(ctx, initVal, structType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
            }
            return local;
        }
        if (WholeCopySource(key, structType) is { } copySrc)
        {
            copySrc.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            return local;
        }
        var td = mem.TypeDefOf(structType);
        if (td < 0) return local;
        MaterializeFields(ctx, new LocalExpr(local), td, structType, key, baseOffset: 0, depth: 0);
        return local;
    }

    private void MaterializeFields(EmitContext ctx, Expr rootTarget, int td, TypeSignature structType, long key, int baseOffset, int depth)
    {
        if (depth > 6) return;
        foreach (var f in mem.FieldsOf(td, structType).Where(f => !f.IsStatic))
        {
            var off = baseOffset + f.Offset;
            var ft = mem.FieldType(f, structType);
            var fsz = mem.ValueSize(ft);
            var pending = regs.GetSlot(key + off);
            if (pending is StructChunkExpr chunk)
            {
                if (!mem.Store(ctx, new AddressExpr(rootTarget), null, 1, off, chunk.Size, chunk)
                    && chunk.Source.Type is not null
                    && mem.TypeDefOf(chunk.Source.Type) is var srcTd and >= 0
                    && Expr.KindOf(ft) == ValueKind.Struct && !mem.IsEnum(ft)
                    && mem.TypeDefOf(ft) is var dstSubTd and >= 0)
                {
                    MaterializeChunkIntoSubStruct(ctx, rootTarget, dstSubTd, ft, off, chunk, srcTd, key, depth + 1);
                }
                continue;
            }
            if (pending is not null)
            {
                var isNestedStruct = Expr.KindOf(ft) == ValueKind.Struct && !mem.IsEnum(ft);
                var wholeMatch = pending.Type is { } pType && SignatureComparer.Default.Equals(pType, ft);
                if (isNestedStruct && !wholeMatch && mem.TypeDefOf(ft) is var subTd and >= 0)
                {
                    if (WholeCopySource(key + off, ft) is { } subCopy
                        && mem.StructField(rootTarget, td, off, stopAtExactField: true) is FieldExpr subCopyFe)
                    {
                        new AddressExpr(subCopyFe.Instance).Emit(ctx);
                        subCopy.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Stfld, subCopyFe.Field);
                        continue;
                    }
                    if (mem.StructField(rootTarget, td, off, stopAtExactField: true) is FieldExpr subFe)
                    {
                        MaterializeFields(ctx, subFe, subTd, ft, key + off, baseOffset: 0, depth + 1);
                        continue;
                    }
                }
                if (mem.StructField(rootTarget, td, off, stopAtExactField: true) is FieldExpr exactFe
                    && (!isNestedStruct || wholeMatch))
                {
                    new AddressExpr(exactFe.Instance).Emit(ctx);
                    Expr.EmitAs(ctx, pending, exactFe.Type!);
                    ctx.IL.Add(CilOpCodes.Stfld, exactFe.Field);
                    continue;
                }
                if (mem.StructField(rootTarget, td, off, desiredSize: Math.Max(1, fsz)) is FieldExpr leafFe)
                {
                    new AddressExpr(leafFe.Instance).Emit(ctx);
                    Expr.EmitAs(ctx, pending, leafFe.Type!);
                    ctx.IL.Add(CilOpCodes.Stfld, leafFe.Field);
                    continue;
                }
                continue;
            }
            // No direct slot at `key + off`: check whether nested scalar lanes exist inside this struct field.
            if (Expr.KindOf(ft) == ValueKind.Struct && !mem.IsEnum(ft)
                && mem.TypeDefOf(ft) is var nestedTd and >= 0 && fsz > 0)
            {
                if (WholeCopySource(key + off, ft) is { } subCopy
                    && mem.StructField(rootTarget, td, off, stopAtExactField: true) is FieldExpr subCopyFe)
                {
                    new AddressExpr(subCopyFe.Instance).Emit(ctx);
                    subCopy.Emit(ctx);
                    ctx.IL.Add(CilOpCodes.Stfld, subCopyFe.Field);
                    continue;
                }
                var hasAnySubSlot = false;
                for (var delta = 1; delta < fsz; delta++)
                    if (regs.GetSlot(key + off + delta) is not null) { hasAnySubSlot = true; break; }
                if (hasAnySubSlot && mem.StructField(rootTarget, td, off, stopAtExactField: true) is FieldExpr subFe)
                {
                    MaterializeFields(ctx, subFe, nestedTd, ft, key + off, baseOffset: 0, depth + 1);
                }
            }
        }
    }

    private void MaterializeChunkIntoSubStruct(EmitContext ctx, Expr rootTarget, int subTd, TypeSignature subType, int baseOff, StructChunkExpr chunk, int srcTd, long key, int depth)
    {
        if (depth > 6) return;
        foreach (var sf in mem.FieldsOf(subTd, subType).Where(f => !f.IsStatic))
        {
            var leafOff = baseOff + sf.Offset;
            var sft = mem.FieldType(sf, subType);
            var ssz = Math.Max(1, mem.ValueSize(sft));
            var relOff = leafOff - baseOff;
            if (relOff >= 0 && relOff + ssz <= chunk.Size
                && mem.StructField(chunk.Source, srcTd, chunk.Offset + relOff, desiredSize: ssz) is { } srcField
                && mem.StructField(rootTarget, mem.TypeDefOf(rootTarget.Type), leafOff, desiredSize: ssz) is FieldExpr dstField)
            {
                new AddressExpr(dstField.Instance).Emit(ctx);
                Expr.EmitAs(ctx, srcField, dstField.Type!);
                ctx.IL.Add(CilOpCodes.Stfld, dstField.Field);
            }
        }
    }
}
