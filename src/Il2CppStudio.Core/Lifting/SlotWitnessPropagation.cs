using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Slot-witness propagation over a completed body. A reinterpretation
/// intrinsic whose producer is already proven — a reference-typed
/// field/parameter/local/call result, a string literal, a proven-zero
/// spill local, or the null constant — and whose target slot type is
/// known carries no missing identity: the value flows into a slot of
/// exactly that type, so the faithful managed expression is a
/// <c>castclass</c> (reference target) or <c>ldnull</c> (proven
/// zero), never a bit
/// reinterpretation. The same witness retypes an integer spill local
/// when every store writes a proven reference (or zero) and every
/// load is consumed by a reinterpretation into one agreed reference
/// type: the local was a reference that lost its identity in a
/// register spill, and retyping it (with a cast at each store whose
/// proven type differs) restores exactly that. An asm producer is
/// recovered only when its payload itself proves the value: a zero
/// register read is null, and an allocation marker naming exactly
/// the target type is a zeroed allocation of that type, materialised
/// as an uninitialized object when the target definition is present
/// and concrete.
///
/// A spill or join local may also carry an unproven integer arm:
/// when every load flows into one agreed reference slot and every
/// store is a proven reference of that slot type (or object), zero,
/// or a proven-integer producer whose identity is unproven (an
/// unresolved-call result, a non-zero constant, arithmetic, an asm
/// dereference, an integer field/local/argument/call result), the
/// local is retyped to the slot type and the reinterpretation moves
/// from each load to each unproven store, where it stays visible.
/// The agreed slot across all loads is the witness and no arm
/// contradicts it; the unproven bits are never claimed to be that
/// type, only converted at the store exactly as they were converted
/// at every load. The producer must prove an integer stack value of
/// exactly the width the load reinterpretation boxed: a 64-bit
/// producer, or a narrower one behind a 64-bit conversion. A
/// reference, generic, by-reference, floating or unknown-width
/// producer declines, as does a jump straight to the store, which
/// would skip the relocated conversion. Relocation must not
/// increase the intrinsic count, so witnessed loads must at least
/// match relocated stores.
///
/// A struct producer reinterpreted to exactly its single
/// offset-zero field type is that field load, proven by the layout
/// resolver the lifter supplies; a union or other first field
/// declines. A value producer whose type is already proven — the slot type
/// itself, the argument of a nullable slot, an enum and its
/// underlying integer, a signed/unsigned pair of one stack width —
/// likewise carries no missing identity. Identity arithmetic and
/// 64-bit conversions over a proven reference carry that reference
/// into the slot as a castclass, and a join load consumed only by
/// a null test retypes with the local.
///
/// A load of an integer local also inherits the identity of the
/// stores that can reach it: when every control-flow path to the
/// load last-writes the local with a proven zero or a proven
/// reference (or never writes it, reading the zero-initialised
/// local) and the local's address is never taken, those writes
/// prove the load — later unproven stores write a value this
/// load never sees. Any other reaching store, an exception-
/// handler entry, or an address-taken local declines.
///
/// Declines keep the visible residue: any other unclassified
/// producer or store (dereferences and
/// delegate/abstract/interface/string/array or unresolved
/// allocations, and arms whose integer stack width is unproven), a
/// proven reference arm of another role beside a relocated arm, a
/// jump into the middle of a rewritten sequence, an address-taken
/// local, mixed target types across a local's loads, a load consumed
/// by anything but the witnessed slot, generic-parameter producers,
/// and by-reference targets. Nothing here guesses an identity the
/// body does not already prove.
/// </summary>
public static class SlotWitnessPropagation
{
    /// <summary>
    /// Applies the propagation to <paramref name="body"/> in place.
    /// <paramref name="parameters"/> are the metadata parameter types
    /// (excluding <c>this</c>); <paramref name="isStatic"/> selects the
    /// argument indexing. Returns the number of intrinsics removed.
    /// </summary>
    public static int Apply(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        Func<TypeSignature, TypeSignature, IFieldDescriptor?>? firstField = null,
        Func<TypeSignature, (IFieldDescriptor Field, TypeSignature Type)?>? firstFieldPrimitive = null)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoSlotWitness))
            return 0;
        var total = 0;
        // Retyping one spill local can prove the producer of the next
        // (forwarding stores), so iterate to a bounded fixpoint.
        for (var round = 0; round < 4; round++)
        {
            // Each phase can insert instructions, which shifts the
            // indices the control-flow graph is keyed by: rebuild
            // the graph (and the jump-target / proven-zero sets
            // derived from it) between phases so no proof ever
            // reads a stale predecessor list.
            var jumpTargets = JumpTargets(body);
            var graph = BodyGraph.Build(body);
            var provenZero = ProvenZeroLocals(body, jumpTargets);
            var rewritten = RetypeSpillLocals(body, intrinsics, module, parameters, isStatic, jumpTargets, graph, provenZero, round);
            jumpTargets = JumpTargets(body);
            graph = BodyGraph.Build(body);
            provenZero = ProvenZeroLocals(body, jumpTargets);
            rewritten += RewriteDirectProducers(body, intrinsics, module, parameters, isStatic, jumpTargets, graph, provenZero, firstField, firstFieldPrimitive);
            jumpTargets = JumpTargets(body);
            graph = BodyGraph.Build(body);
            provenZero = ProvenZeroLocals(body, jumpTargets);
            rewritten += RewriteProvenZeroConsumptions(body, intrinsics, module, parameters, isStatic, jumpTargets, graph, provenZero);
            total += rewritten;
            if (rewritten == 0) break;
        }
        return total;
    }

    // ---- direct producer -> reinterpretation ----------------------------

    private static int RewriteDirectProducers(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero,
        Func<TypeSignature, TypeSignature, IFieldDescriptor?>? firstField,
        Func<TypeSignature, (IFieldDescriptor Field, TypeSignature Type)?>? firstFieldPrimitive)
    {
        var instructions = body.Instructions;
        var rewritten = 0;
        for (var i = 0; i < instructions.Count; i++)
        {
            if (!TryMatchReinterpret(body, intrinsics, i, out var box, out var call, out var target)
                || target is null || target is ByReferenceTypeSignature)
                continue;
            if ((box is not null && jumpTargets.Contains(box)) || jumpTargets.Contains(call))
            {
                // A jump into the middle of the sequence declines
                // every rewrite; rank how often that, rather than a
                // missing producer proof, keeps the residue.
                if (ShapeCounters.Enabled)
                    ShapeCounters.Hit(
                        $"slot-witness-skip:jump:producer={ProducerForm(body, instructions[i])}"
                        + $":box={(box is null ? "no" : "yes")}:target={target.ElementType}"
                        + $":consumer={(i + (box is null ? 2 : 3) < instructions.Count ? instructions[i + (box is null ? 2 : 3)].OpCode.Code.ToString().ToLowerInvariant() : "end")}");
                continue;
            }
            var producer = instructions[i];
            if (producer.OpCode.Code == CilCode.Box)
            {
                // A box producer with a second box before the
                // reinterpretation: the inner box operand category
                // and the consumer rank whether the outer box is a
                // manufactured placeholder over proven bits or a
                // real value whose slot identity is missing.
                if (box is not null && ShapeCounters.Enabled)
                {
                    static string BoxCat(object? operand)
                    {
                        var sig = TypeOperandSignature(operand);
                        return sig switch
                        {
                            null => "untyped",
                            GenericParameterSignature => "typeparam",
                            _ when sig.FullName.StartsWith("System.", StringComparison.Ordinal)
                                => sig.ElementType.ToString(),
                            _ when sig.IsValueType => "struct",
                            _ => "class",
                        };
                    }
                    ShapeCounters.Hit(
                        $"slot-witness-box-producer:inner={BoxCat(producer.Operand)}"
                        + $":outer={BoxCat(box.Operand)}:target={target.ElementType}"
                        + $":before={(i > 0 ? ProducerForm(body, instructions[i - 1]) : "start")}"
                        + $":consumer={(i + 3 < instructions.Count ? instructions[i + 3].OpCode.Code.ToString().ToLowerInvariant() : "end")}");
                }
                // A box whose operand type is proven flows exactly
                // into an object/ValueType slot: the box itself is
                // the witnessed conversion, no reinterpretation.
                if (box is null
                    && (target.ElementType == ElementType.Object
                        || target.ElementType == ElementType.ValueType)
                    && TypeOperandSignature(producer.Operand) is { IsValueType: true }
                    && !jumpTargets.Contains(call))
                {
                    Nop(call);
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-box:target={target.ElementType}");
                }
                continue;
            }
            var kind = ProducerKind(body, producer, module, parameters, isStatic, provenZero, out var source);
            if (kind == Producer.None && !target.IsValueType
                && LoadLocalOf(body, producer) is { } spill
                && IsIntegerLocal(spill))
            {
                kind = DominatingStoreKind(body, intrinsics, i, spill, module,
                    parameters, isStatic, jumpTargets, graph, provenZero, out source);
                if (kind != Producer.None)
                    ShapeCounters.Hit(
                        $"slot-witness-dominating-store:kind={(kind == Producer.Zero ? "zero" : "ref")}"
                        + $":target={target.ElementType}");
            }
            if (kind == Producer.Reference && target.IsValueType
                && target.ElementType is ElementType.I8 or ElementType.U8
                    or ElementType.I or ElementType.U or ElementType.I4 or ElementType.U4
                && TryCompareWitness(body, i + (box is null ? 1 : 2), jumpTargets))
            {
                Nop(box);
                Nop(call);
                rewritten++;
                ShapeCounters.Hit($"slot-witness-compare:target={target.ElementType}");
                continue;
            }
            if (kind == Producer.None && !target.IsValueType
                && TryRewriteAsmProducer(body, intrinsics, module, i, box, call, target, jumpTargets))
            {
                rewritten++;
                // The allocation rewrite can insert a castclass,
                // shifting later indices past the graph.
                jumpTargets = JumpTargets(body);
                graph = BodyGraph.Build(body);
                provenZero = ProvenZeroLocals(body, jumpTargets);
                continue;
            }
            // A proven-zero integer producer is still a value
            // producer for a value slot (its stack type is proven);
            // the reference/zero handling below only covers
            // reference slots.
            var countBefore = instructions.Count;
            // A proven struct value flowing into a reference slot is
            // also a value-producer question (first-field extraction
            // when the slot type is exactly the offset-zero field);
            // the reference castclass below must not pre-empt it,
            // and a decline there still falls through to it.
            if ((kind == Producer.None || target.IsValueType
                    || ProducerValueType(body, producer, module, parameters, isStatic)
                        is { IsValueType: true })
                && TryRewriteValueProducer(body, intrinsics, module, parameters, isStatic,
                    i, box, call, target, jumpTargets, graph, provenZero, firstField,
                    firstFieldPrimitive))
            {
                rewritten++;
                if (instructions.Count != countBefore)
                {
                    // The first-field extraction inserted an
                    // instruction, shifting later indices past the
                    // graph: rebuild before any further proof.
                    jumpTargets = JumpTargets(body);
                    graph = BodyGraph.Build(body);
                    provenZero = ProvenZeroLocals(body, jumpTargets);
                }
                continue;
            }
            if (kind == Producer.None)
            {
                if (ShapeCounters.Enabled)
                    ShapeCounters.Hit($"slot-witness-decline:producer={ProducerForm(body, producer)}"
                        + $":target={(target.IsValueType ? "value" : "ref")}:{target.ElementType}"
                        + $":box={(box is null ? "no" : "yes")}"
                        + AsmDeclineDetail(body, intrinsics, i, target,
                            i + (box is null ? 2 : 3))
                        + ProducerDeclineDetail(body, intrinsics, i, module, parameters,
                            isStatic, jumpTargets, graph, provenZero, target,
                            i + (box is null ? 2 : 3))
                        + $":consumer2={(i + (box is null ? 2 : 3) < instructions.Count ? instructions[i + (box is null ? 2 : 3)].OpCode.Code.ToString().ToLowerInvariant() : "end")}"
                        + $":srctype={(ProducerValueType(body, producer, module, parameters, isStatic) is { } srcType ? srcType.ElementType.ToString() : "none")}"
                        + $":boxoperand={(box is not null && TypeOperandSignature(box.Operand) is { } boxType ? boxType.ElementType.ToString() : "none")}");
                continue;
            }

            if (!target.IsValueType)
            {
                if (kind == Producer.Zero)
                {
                    producer.OpCode = CilOpCodes.Ldnull;
                    producer.Operand = null;
                    Nop(box);
                    Nop(call);
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-null:target={target.ElementType}");
                }
                else if (kind == Producer.Reference && source is not null)
                {
                    if (SignatureComparer.Default.Equals(source, target))
                    {
                        Nop(box);
                        Nop(call);
                    }
                    else if (target is GenericParameterSignature)
                    {
                        // castclass to a generic parameter is not valid
                        // CIL; unbox.any is the witnessed conversion.
                        ReplaceWith(box ?? call, CilOpCodes.Unbox_Any, Expr.TypeToken(target));
                        if (box is not null) Nop(call);
                    }
                    else
                    {
                        ReplaceWith(box ?? call, CilOpCodes.Castclass, Expr.TypeToken(target));
                        if (box is not null) Nop(call);
                    }
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-castclass:target={target.ElementType}");
                }
            }
            if (kind == Producer.Reference && target.IsValueType && ShapeCounters.Enabled)
                ShapeCounters.Hit(
                    $"slot-witness-ref-primitive:producer={ProducerForm(body, producer)}"
                    + $":target={target.ElementType}"
                    + $":consumer={(i + (box is null ? 2 : 3) < instructions.Count ? instructions[i + (box is null ? 2 : 3)].OpCode.Code.ToString().ToLowerInvariant() : "end")}"
                    + ConsumerDetail(body, i + (box is null ? 2 : 3)));
            // A reference producer into a value slot is pointer-bit
            // extraction (masking, native-call arguments), not
            // unboxing: without proof the slot holds a boxed value
            // it declines and keeps the visible residue.
        }
        return rewritten;
    }

    // Identity arithmetic ending at producerIndex: an all-ones
    // mask, or add/or/xor/sub of zero, over a single proven push,
    // with the constant on either side and an optional 64-bit
    // conversion of the proven value in between. The proven push
    // index and every identity instruction around it are returned;
    // a jump into any of them declines, since it would execute
    // the operation on an unknown stack. Anything else (a partial
    // mask, a nonzero addend, a wider expression) declines.
    private static bool TryMatchIdentityArithmetic(CilMethodBody body, int producerIndex,
        HashSet<CilInstruction> jumpTargets,
        out int provenIndex, out List<int> identityIndices)
    {
        provenIndex = -1;
        identityIndices = [];
        var instructions = body.Instructions;
        if (producerIndex < 2 || jumpTargets.Contains(instructions[producerIndex]))
            return false;
        var op = instructions[producerIndex].OpCode.Code;
        if (op is not (CilCode.And or CilCode.Add or CilCode.Or or CilCode.Xor or CilCode.Sub))
            return false;
        bool IsIdentityConstant(CilInstruction ins) =>
            op == CilCode.And ? IsAllOnesConstant(ins) : IsZeroConstant(ins);
        bool IsConversion(CilInstruction ins) => ins.OpCode.Code is
            CilCode.Conv_I or CilCode.Conv_I8 or CilCode.Conv_U or CilCode.Conv_U8;
        // Layouts, proven push first or constant first, each with
        // an optional conversion of the proven value. Sub of zero
        // is identity only with the proven value first.
        (int Proven, int[] Identity)[] layouts =
        [
            (producerIndex - 2, [producerIndex - 1, producerIndex]),
            (producerIndex - 1, [producerIndex - 2, producerIndex]),
            (producerIndex - 3, [producerIndex - 2, producerIndex - 1, producerIndex]),
            (producerIndex - 2, [producerIndex - 3, producerIndex - 1, producerIndex]),
        ];
        for (var layout = 0; layout < layouts.Length; layout++)
        {
            var (proven, identity) = layouts[layout];
            if (proven < 0 || identity.Any(j => j < 0)) continue;
            if (op == CilCode.Sub && layout is 1 or 3) continue;
            var constant = layout switch
            {
                0 => producerIndex - 1,
                1 => producerIndex - 2,
                2 => producerIndex - 1,
                _ => producerIndex - 3,
            };
            if (!IsIdentityConstant(instructions[constant])) continue;
            if (layout == 2 && !IsConversion(instructions[producerIndex - 2])) continue;
            if (layout == 3 && !IsConversion(instructions[producerIndex - 1])) continue;
            if (identity.Any(j => jumpTargets.Contains(instructions[j]))) continue;
            if (jumpTargets.Contains(instructions[proven])
                && identity.Any(j => j < proven)) continue;
            provenIndex = proven;
            identityIndices = [.. identity];
            return true;
        }
        return false;
    }

    // A value producer whose type is already proven: the same type
    // as the slot, the argument type of a nullable slot, an enum
    // flowing to its underlying integer (or the reverse), and a
    // signed/unsigned pair of one stack width carry no missing
    // identity, so the reinterpretation drops (or becomes the
    // nullable constructor). A conversion or identity arithmetic
    // over a proven reference producer likewise carries that
    // reference into the slot as a castclass. Anything else — a
    // float/integer bit cast, a struct extraction, a boolean
    // manufactured from an arbitrary integer — declines.
    private static bool TryRewriteValueProducer(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        int producerIndex, CilInstruction? box, CilInstruction call,
        TypeSignature target, HashSet<CilInstruction> jumpTargets,
        BodyGraph graph, HashSet<CilLocalVariable> provenZero,
        Func<TypeSignature, TypeSignature, IFieldDescriptor?>? firstField,
        Func<TypeSignature, (IFieldDescriptor Field, TypeSignature Type)?>? firstFieldPrimitive)
    {
        var instructions = body.Instructions;
        var producer = instructions[producerIndex];

        // Identity arithmetic / conversion over a proven reference:
        // the bits are the reference, the slot witness is a cast.
        if (!target.IsValueType && producerIndex >= 1)
        {
            var provenIndex = -1;
            var identityIndices = new List<int>();
            if (producer.OpCode.Code is CilCode.Conv_I or CilCode.Conv_I8
                or CilCode.Conv_U or CilCode.Conv_U8
                && !jumpTargets.Contains(producer))
            {
                provenIndex = producerIndex - 1;
                identityIndices.Add(producerIndex);
            }
            else if (TryMatchIdentityArithmetic(body, producerIndex, jumpTargets,
                    out var matchedProven, out var matchedIdentity))
            {
                provenIndex = matchedProven;
                identityIndices = matchedIdentity;
            }
            if (provenIndex >= 0)
            {
                var kind = ProducerKind(body, instructions[provenIndex], module, parameters,
                    isStatic, provenZero, out var source);
                if (kind == Producer.None
                    && LoadLocalOf(body, instructions[provenIndex]) is { } spill
                    && IsIntegerLocal(spill))
                    kind = DominatingStoreKind(body, intrinsics, provenIndex, spill, module,
                        parameters, isStatic, jumpTargets, graph, provenZero, out source);
                if (kind == Producer.Zero)
                {
                    instructions[provenIndex].OpCode = CilOpCodes.Ldnull;
                    instructions[provenIndex].Operand = null;
                    foreach (var j in identityIndices) Nop(instructions[j]);
                    Nop(box);
                    Nop(call);
                    ShapeCounters.Hit("slot-witness-identity-arith:null");
                    return true;
                }
                if (kind == Producer.Reference && source is not null)
                {
                    foreach (var j in identityIndices) Nop(instructions[j]);
                    if (SignatureComparer.Default.Equals(source, target))
                    {
                        Nop(box);
                        Nop(call);
                    }
                    else
                    {
                        ReplaceWith(box ?? call,
                            target is GenericParameterSignature
                                ? CilOpCodes.Unbox_Any : CilOpCodes.Castclass,
                            Expr.TypeToken(target));
                        if (box is not null) Nop(call);
                    }
                    ShapeCounters.Hit("slot-witness-identity-arith:castclass");
                    return true;
                }
            }
        }

        var sourceType = ProducerValueType(body, producer, module, parameters, isStatic);
        if (sourceType is null) return false;

        // First-field extraction: a struct value reinterpreted to
        // exactly the type of its single offset-zero field is that
        // field load, whether the field is a value or a reference:
        // the low bytes of the struct are that field either way, so
        // a boxed struct flowing into a class slot whose type is
        // exactly its first field is the field load, not a box. The
        // field identity comes from the layout resolver, never from
        // the slot alone: a union, an enum, or a first field of
        // another type declines and stays residue.
        int EmitFirstField(IFieldDescriptor first)
        {
            if (LoadLocalOf(body, producer) is { } structLocal)
            {
                ReplaceWith(producer, CilOpCodes.Ldloca, structLocal);
                ReplaceWith(box ?? call, CilOpCodes.Ldfld, first);
                if (box is not null) Nop(call);
                return producerIndex + (box is null ? 1 : 2);
            }
            if (producer.OpCode.Code is CilCode.Ldarg or CilCode.Ldarg_S
                or CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3
                && producer.Operand is AsmResolver.DotNet.Collections.Parameter parameter)
            {
                ReplaceWith(producer, CilOpCodes.Ldarga, parameter);
                ReplaceWith(box ?? call, CilOpCodes.Ldfld, first);
                if (box is not null) Nop(call);
                return producerIndex + (box is null ? 1 : 2);
            }
            // Any other struct producer (field load, call result)
            // materialises into a temp local first, so the field
            // load reads the same value the reinterpretation did.
            var temp = new CilLocalVariable(sourceType);
            body.LocalVariables.Add(temp);
            if (box is not null)
            {
                ReplaceWith(box, CilOpCodes.Stloc, temp);
                ReplaceWith(call, CilOpCodes.Ldloca, temp);
                instructions.Insert(producerIndex + 3,
                    new CilInstruction(CilOpCodes.Ldfld, first));
                return producerIndex + 3;
            }
            ReplaceWith(call, CilOpCodes.Ldfld, first);
            instructions.Insert(producerIndex + 1,
                new CilInstruction(CilOpCodes.Ldloca, temp));
            instructions.Insert(producerIndex + 1,
                new CilInstruction(CilOpCodes.Stloc, temp));
            return producerIndex + 3;
        }
        if (firstField is not null && sourceType.IsValueType
            && !SignatureComparer.Default.Equals(sourceType, target)
            && firstField(sourceType, target) is { } first)
        {
            EmitFirstField(first);
            ShapeCounters.Hit($"slot-witness-value:first-field:{target.ElementType}");
            return true;
        }
        // First-field primitive extraction: the offset-zero field is
        // a proven primitive and the slot is a primitive the field
        // bits convert to exactly (integer narrowing or widening,
        // float width change). The field load plus that
        // exact conversion is the whole value; boolean manufacture
        // declines.
        if (firstFieldPrimitive is not null && sourceType.IsValueType
            && IsPrimitive(target)
            && firstFieldPrimitive(sourceType) is { } primitiveFirst
            && TryPrimitiveConversion(module, primitiveFirst.Type, target,
                out var fieldConversion))
        {
            var fieldIndex = EmitFirstField(primitiveFirst.Field);
            if (fieldConversion is { } conversion)
                instructions.Insert(fieldIndex + 1, conversion);
            ShapeCounters.Hit(
                $"slot-witness-value:first-field-primitive:{primitiveFirst.Type.ElementType}"
                + $"->{target.ElementType}");
            return true;
        }

        if (target is GenericInstanceTypeSignature
                { GenericType.FullName: "System.Nullable`1" } nullable
            && nullable.TypeArguments.Count == 1
            && SignatureComparer.Default.Equals(nullable.TypeArguments[0], sourceType))
        {
            var ctor = new MemberReference(Expr.TypeToken(target), ".ctor",
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [sourceType]));
            ReplaceWith(box ?? call, CilOpCodes.Newobj, ctor);
            if (box is not null) Nop(call);
            ShapeCounters.Hit("slot-witness-value:nullable");
            return true;
        }
        var sameType = SignatureComparer.Default.Equals(sourceType, target);
        var enumToUnderlying = EnumRegistry.TryGetUnderlying(sourceType, out var sourceKind)
            && StackKindOf(target) == sourceKind
            && target.ElementType is ElementType.I4 or ElementType.U4
                or ElementType.I8 or ElementType.U8;
        var underlyingToEnum = EnumRegistry.TryGetUnderlying(target, out var targetKind)
            && StackKindOf(sourceType) == targetKind
            && sourceType.ElementType is ElementType.I4 or ElementType.U4
                or ElementType.I8 or ElementType.U8
                or ElementType.Boolean or ElementType.Char;
        var signedPair = (sourceType.ElementType, target.ElementType) is
            (ElementType.I4, ElementType.U4) or (ElementType.U4, ElementType.I4)
            or (ElementType.I8, ElementType.U8) or (ElementType.U8, ElementType.I8)
            or (ElementType.I, ElementType.U) or (ElementType.U, ElementType.I)
            or (ElementType.Boolean, ElementType.I4) or (ElementType.Boolean, ElementType.U4)
            or (ElementType.Char, ElementType.I4) or (ElementType.Char, ElementType.U4);
        if (!sameType && !enumToUnderlying && !underlyingToEnum && !signedPair)
        {
            // A proven primitive producer into a primitive slot the
            // bits convert to exactly: integer narrowing by
            // truncation, widening by the proven type's own
            // extension, float width change by numeric conversion.
            // A manufactured boolean declines.
            if (IsPrimitive(sourceType) && IsPrimitive(target)
                && TryPrimitiveConversion(module, sourceType, target, out var conversion))
            {
                if (conversion is { } convert)
                {
                    var slot = box ?? call;
                    slot.OpCode = convert.OpCode;
                    slot.Operand = convert.Operand;
                    if (box is not null) Nop(call);
                }
                else
                {
                    Nop(box);
                    Nop(call);
                }
                ShapeCounters.Hit(
                    $"slot-witness-value:primitive:{sourceType.ElementType}"
                    + $"->{target.ElementType}");
                return true;
            }
            if (ShapeCounters.Enabled)
                ShapeCounters.Hit(
                    $"slot-witness-value-decline:producer={ProducerForm(body, producer)}"
                    + $":src={sourceType.ElementType}:target={target.ElementType}");
            return false;
        }
        Nop(box);
        Nop(call);
        ShapeCounters.Hit("slot-witness-value:"
            + (sameType ? "same-type"
                : enumToUnderlying ? "enum-underlying"
                : underlyingToEnum ? "underlying-enum" : "signed-pair"));
        return true;
    }


    private static bool IsPrimitive(TypeSignature type) => type.ElementType is
        ElementType.Boolean or ElementType.Char or ElementType.I1 or ElementType.U1
        or ElementType.I2 or ElementType.U2 or ElementType.I4 or ElementType.U4
        or ElementType.I8 or ElementType.U8 or ElementType.R4 or ElementType.R8;

    private static int PrimitiveWidth(ElementType type) => type switch
    {
        ElementType.Boolean or ElementType.I1 or ElementType.U1 => 1,
        ElementType.Char or ElementType.I2 or ElementType.U2 => 2,
        ElementType.I4 or ElementType.U4 or ElementType.R4 => 4,
        _ => 8,
    };

    private static bool IsUnsignedPrimitive(ElementType type) => type is
        ElementType.Boolean or ElementType.Char or ElementType.U1 or ElementType.U2
        or ElementType.U4 or ElementType.U8;

    private static bool IsFloatPrimitive(ElementType type) =>
        type is ElementType.R4 or ElementType.R8;

    /// <summary>
    /// The exact conversion instruction carrying a proven primitive
    /// value into a primitive slot; a null conversion means the
    /// stack value already is the slot value. False declines:
    /// boolean manufacture and any width the bits do not
    /// determine.
    /// </summary>
    private static bool TryPrimitiveConversion(
        ModuleDefinition module, TypeSignature source, TypeSignature target,
        out CilInstruction? conversion)
    {
        conversion = null;
        var src = source.ElementType;
        var dst = target.ElementType;
        if (src == dst) return true;
        var srcWidth = PrimitiveWidth(src);
        var dstWidth = PrimitiveWidth(dst);
        if (IsFloatPrimitive(src) && IsFloatPrimitive(dst))
        {
            // A proven float into a float slot of another width is
            // the numeric conversion; a bit reinterpretation across
            // widths has no defined bits to preserve.
            conversion = new CilInstruction(
                dst == ElementType.R8 ? CilOpCodes.Conv_R8 : CilOpCodes.Conv_R4);
            return true;
        }
        if (IsFloatPrimitive(src) || IsFloatPrimitive(dst))
        {
            // A float/integer slot change is ambiguous between a
            // bit cast and a numeric conversion the stack did not
            // perform; it declines and stays visible.
            return false;
        }
        if (dst == ElementType.Boolean)
        {
            // A wider integer manufactured into a boolean invents
            // the normalisation; only a byte-width value is exact.
            return false;
        }
        if (srcWidth > dstWidth)
        {
            AsmResolver.PE.DotNet.Cil.CilOpCode? opcode = dst switch
            {
                ElementType.I1 => CilOpCodes.Conv_I1,
                ElementType.U1 => CilOpCodes.Conv_U1,
                ElementType.Char or ElementType.U2 => CilOpCodes.Conv_U2,
                ElementType.I2 => CilOpCodes.Conv_I2,
                ElementType.I4 => CilOpCodes.Conv_I4,
                ElementType.U4 => CilOpCodes.Conv_U4,
                _ => null,
            };
            if (opcode is null) return false;
            conversion = new CilInstruction(opcode.Value);
            return true;
        }
        if (srcWidth < dstWidth)
        {
            // The producer type is proven, so widening is that
            // type's own conversion: unsigned, boolean and char
            // zero-extend, signed sign-extends. The stack value
            // already carries the extension at 32-bit width.
            if (dstWidth <= 4) return true;
            conversion = new CilInstruction(IsUnsignedPrimitive(src)
                ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8);
            return true;
        }
        // Same width, signedness only: the stack value is unchanged.
        return true;
    }

    private static ValueKind StackKindOf(TypeSignature type) =>
        EnumRegistry.TryGetUnderlying(type, out var kind) ? kind
        : type.ElementType switch
        {
            ElementType.Boolean or ElementType.Char or ElementType.I1 or ElementType.U1
                or ElementType.I2 or ElementType.U2 or ElementType.I4 or ElementType.U4
                => ValueKind.I4,
            ElementType.I8 or ElementType.U8 => ValueKind.I8,
            ElementType.R4 => ValueKind.R4,
            ElementType.R8 => ValueKind.R8,
            ElementType.I or ElementType.U => ValueKind.Native,
            _ => ValueKind.Struct,
        };

    // The proven value type a producer instruction leaves on the
    // stack, or null when the instruction alone does not prove it.
    private static TypeSignature? ProducerValueType(CilMethodBody body, CilInstruction ins,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic)
    {
        var corLib = module.CorLibTypeFactory;
        switch (ins.OpCode.Code)
        {
            case CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
                or CilCode.Ldloc_2 or CilCode.Ldloc_3:
                return LoadLocalOf(body, ins)?.VariableType;
            case CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1
                or CilCode.Ldarg_2 or CilCode.Ldarg_3:
            {
                if (ins.Operand is AsmResolver.DotNet.Collections.Parameter parameter)
                    return parameter.ParameterType;
                var index = ArgumentIndex(ins);
                var parameterIndex = isStatic ? index : index - 1;
                return parameterIndex >= 0 && parameterIndex < parameters.Count
                    ? parameters[parameterIndex] : null;
            }
            case CilCode.Ldfld or CilCode.Ldsfld:
                return (ins.Operand as IFieldDescriptor)?.Signature?.FieldType;
            case CilCode.Call or CilCode.Callvirt:
                return ins.Operand is IMethodDescriptor method
                    && method.DeclaringType?.FullName
                        != Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? method.Signature?.ReturnType : null;
            case CilCode.Ldc_I4 or CilCode.Ldc_I4_S or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1
                or CilCode.Ldc_I4_2 or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5
                or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 or CilCode.Ldc_I4_M1:
                return corLib.Int32;
            case CilCode.Ldc_I8: return corLib.Int64;
            case CilCode.Ldc_R4: return corLib.Single;
            case CilCode.Ldc_R8: return corLib.Double;
            case CilCode.Conv_I1: return corLib.SByte;
            case CilCode.Conv_U1: return corLib.Byte;
            case CilCode.Conv_I2: return corLib.Int16;
            case CilCode.Conv_U2: return corLib.UInt16;
            case CilCode.Conv_I4: return corLib.Int32;
            case CilCode.Conv_U4: return corLib.UInt32;
            case CilCode.Conv_I8: return corLib.Int64;
            case CilCode.Conv_U8: return corLib.UInt64;
            case CilCode.Conv_R4: return corLib.Single;
            case CilCode.Conv_R8 or CilCode.Conv_R_Un: return corLib.Double;
            case CilCode.Conv_I: return corLib.IntPtr;
            case CilCode.Conv_U: return corLib.UIntPtr;
            case CilCode.Castclass or CilCode.Isinst or CilCode.Unbox_Any:
                return TypeOperandSignature(ins.Operand);
            case CilCode.Ldelem:
                return TypeOperandSignature(ins.Operand);
            default:
                return null;
        }
    }

    private static bool IsAllOnesConstant(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldc_I4_M1 => true,
        CilCode.Ldc_I4 => ins.Operand is int i32 && i32 == -1,
        CilCode.Ldc_I8 => ins.Operand is long i64 && i64 == -1,
        _ => false,
    };

    // An asm producer whose payload itself proves the value: a zero
    // register read is exactly null, and an allocation marker naming
    // exactly the target slot type is exactly a zeroed allocation of
    // that type before any constructor runs. The allocation form is
    // materialised as an uninitialized object only when the target
    // definition is present and concrete: delegate, abstract,
    // interface, string and array allocations have no such form and
    // decline, as does every other asm payload (register reads,
    // dereferences and unresolved allocations carry no identity the
    // slot alone can prove). No constructor is recreated.
    private static bool TryRewriteAsmProducer(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, int producerIndex, CilInstruction? box, CilInstruction call,
        TypeSignature target, HashSet<CilInstruction> jumpTargets)
    {
        var instructions = body.Instructions;
        if (producerIndex <= 0 || jumpTargets.Contains(instructions[producerIndex])
            || instructions[producerIndex].Operand is not IMethodDescriptor method
            || !ReferenceEquals(method, intrinsics.Asm)
            || instructions[producerIndex - 1].OpCode.Code != CilCode.Ldstr
            || instructions[producerIndex - 1].Operand is not string payload)
            return false;
        var payloadInstruction = instructions[producerIndex - 1];
        if (payload is "xzr" or "wzr" or "0" or "0x0")
        {
            payloadInstruction.OpCode = CilOpCodes.Ldnull;
            payloadInstruction.Operand = null;
            Nop(instructions[producerIndex]);
            Nop(box);
            Nop(call);
            ShapeCounters.Hit($"slot-witness-asm-zero:target={target.ElementType}");
            return true;
        }
        if (!payload.StartsWith("il2cpp_codegen_object_new(", StringComparison.Ordinal)
            || !payload.EndsWith(")", StringComparison.Ordinal)
            || payload[26..^1] != target.FullName
            || target is GenericParameterSignature or SzArrayTypeSignature or ArrayTypeSignature
            || target.FullName == "System.String")
            return false;
        var definition = (target as GenericInstanceTypeSignature)?.GenericType as TypeDefinition
            ?? target.ToTypeDefOrRef() as TypeDefinition;
        if (definition is null || definition.IsAbstract || definition.IsInterface
            || definition.BaseType?.FullName == "System.MulticastDelegate")
            return false;
        var corlib = module.CorLibTypeFactory;
        var typeRef = corlib.CorLibScope.CreateTypeReference("System", "Type");
        payloadInstruction.OpCode = CilOpCodes.Ldtoken;
        payloadInstruction.Operand = Expr.TypeToken(target);
        instructions[producerIndex].OpCode = CilOpCodes.Call;
        instructions[producerIndex].Operand = new MemberReference(typeRef, "GetTypeFromHandle",
            MethodSignature.CreateStatic(typeRef.ToTypeSignature(false),
                [corlib.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        var runtimeHelpers = corlib.CorLibScope.CreateTypeReference(
            "System.Runtime.CompilerServices", "RuntimeHelpers");
        var getUninitialized = new MemberReference(runtimeHelpers, "GetUninitializedObject",
            MethodSignature.CreateStatic(corlib.Object, [typeRef.ToTypeSignature(false)]));
        if (box is not null)
        {
            box.OpCode = CilOpCodes.Call;
            box.Operand = getUninitialized;
            call.OpCode = CilOpCodes.Castclass;
            call.Operand = Expr.TypeToken(target);
        }
        else
        {
            call.OpCode = CilOpCodes.Call;
            call.Operand = getUninitialized;
            instructions.Insert(producerIndex + 2,
                new CilInstruction(CilOpCodes.Castclass, Expr.TypeToken(target)));
        }
        ShapeCounters.Hit($"slot-witness-asm-alloc:target={target.ElementType}");
        return true;
    }

    // ---- integer spill local retyping -----------------------------------

    private static int RetypeSpillLocals(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero, int round)
    {
        if (!body.InitializeLocals) return 0;
        var rewritten = 0;
        foreach (var local in body.LocalVariables.ToList())
        {
            if (!IsIntegerLocal(local)) continue;
            if (!TryRetypeLocal(body, intrinsics, module, parameters, isStatic, jumpTargets, graph, provenZero, local, round))
                continue;
            rewritten++;
            // Retyping inserts store conversions, shifting every
            // later index: the next local must be judged against
            // a graph of the body as it now stands.
            jumpTargets = JumpTargets(body);
            graph = BodyGraph.Build(body);
            provenZero = ProvenZeroLocals(body, jumpTargets);
        }
        return rewritten;
    }

    private sealed record StoreInfo(int ProducerIndex, int StoreIndex, Producer Kind,
        TypeSignature? Source, string Form, TypeSignature? BoxType,
        List<int>? IdentityNops = null);

    private static bool TryRetypeLocal(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero,
        CilLocalVariable local, int round)
    {
        var instructions = body.Instructions;
        TypeSignature? target = null;
        var loads = new List<(CilInstruction? Box, CilInstruction Call)>();
        var compareLoads = new List<(CilInstruction? Zero, List<CilInstruction> Identity)>();
        var stores = new List<StoreInfo>();
        var forwardingLoads = 0;
        var addressTaken = false;
        var mixedTargets = false;
        string? otherLoadUse = null;
        var otherLoadIndex = -1;

        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (IsAddressOf(ins, body, local)) addressTaken = true;
            if (IsLoadOf(ins, body, local))
            {
                if (TryMatchReinterpret(body, intrinsics, i, out var box, out var call, out var loadTarget)
                    && loadTarget is not null && !loadTarget.IsValueType
                    && loadTarget is not ByReferenceTypeSignature
                    && (box is null || !jumpTargets.Contains(box)) && !jumpTargets.Contains(call))
                {
                    if (target is null) target = loadTarget;
                    else if (!SignatureComparer.Default.Equals(target, loadTarget)) mixedTargets = true;
                    loads.Add((box, call));
                }
                else if (i + 1 < instructions.Count
                    && StoreLocalOf(body, instructions[i + 1]) is { } forwarded
                    && IsIntegerLocal(forwarded) && !jumpTargets.Contains(instructions[i + 1]))
                {
                    // Forwarding into another spill local: the value
                    // keeps flowing toward its witnessed slot there.
                    forwardingLoads++;
                }
                else if (TryMatchNullTest(body, i + 1, jumpTargets,
                    allowNarrowTruthiness: false, out var zero, out var identity))
                {
                    // Truthiness / zero comparison of the bits is
                    // exactly a null test once the local is retyped
                    // to the witnessed slot.
                    compareLoads.Add((zero, identity));
                }
                else if (otherLoadUse is null)
                {
                    otherLoadUse = i + 1 < instructions.Count
                        ? instructions[i + 1].OpCode.Code.ToString().ToLowerInvariant() : "end";
                    otherLoadIndex = i + 1;
                }
            }
            if (IsStoreTo(ins, body, local))
                stores.Add(ClassifyStore(body, intrinsics, i, module, parameters, isStatic,
                    jumpTargets, graph, provenZero, local));
        }

        // The witness is the agreed slot type across real loads; a
        // local that only forwards has no witness of its own yet.
        if (target is null || loads.Count == 0) return false;

        var unresolved = stores.Count(s => s.Kind == Producer.Unresolved);
        // Beside an unresolved arm, a proven reference of another
        // role contradicts the slot witness: casting it to the slot
        // type would invent a checked cast the body does not prove.
        var wrongRoleArm = unresolved > 0 && stores.Any(s => s.Kind == Producer.Reference
            && s.Source is not null
            && !SignatureComparer.Default.Equals(s.Source, target)
            && s.Source.ElementType != ElementType.Object);
        string? decline =
            addressTaken ? "address-taken"
            : mixedTargets ? "mixed-targets"
            : otherLoadUse is not null ? "load-use-" + otherLoadUse
            : stores.Any(s => s.Kind == Producer.None) ? "other-store"
            : wrongRoleArm ? "wrong-role-arm"
            : loads.Count < unresolved ? "net-increase"
            : null;
        if (decline is not null)
        {
            // Count only witnessed locals, once, in the first round:
            // the shape that still blocks a join, by store arms.
            if (round == 0 && ShapeCounters.Enabled
                && stores.Any(s => s.Kind is Producer.Unresolved or Producer.None))
                ShapeCounters.Hit(
                    $"slot-witness-join-decline:target={TargetCategory(target)}:reason={decline}"
                    + $":stores={StoreArms(stores, target)}:loads{Math.Min(loads.Count, 8)}"
                    + $":forward{Math.Min(forwardingLoads, 8)}"
                    + (otherLoadIndex >= 0 ? ConsumerDetail(body, otherLoadIndex) : "")
                    + (stores.FirstOrDefault(s => s.Kind == Producer.None) is { } other
                        ? AsmDeclineDetail(body, intrinsics, other.ProducerIndex, target, other.StoreIndex)
                        : ""));
            return false;
        }

        // Apply store rewrites back-to-front so insertions do not
        // shift the indices of stores not yet processed.
        foreach (var store in stores.OrderByDescending(s => s.StoreIndex))
        {
            if (store.Kind == Producer.Zero)
            {
                var producer = instructions[store.ProducerIndex];
                producer.OpCode = CilOpCodes.Ldnull;
                producer.Operand = null;
                if (store.IdentityNops is not null)
                    foreach (var j in store.IdentityNops) Nop(instructions[j]);
                for (var j = store.ProducerIndex + 1; j < store.StoreIndex; j++)
                    Nop(instructions[j]);
            }
            else if (store.Kind == Producer.Reference && store.Source is not null)
            {
                // A numeric conversion between a reference producer
                // and the store is a lifter artifact over the same
                // bits; the proven reference needs no conversion.
                if (store.IdentityNops is not null)
                    foreach (var j in store.IdentityNops) Nop(instructions[j]);
                for (var j = store.ProducerIndex + 1; j < store.StoreIndex; j++)
                    Nop(instructions[j]);
                if (!SignatureComparer.Default.Equals(store.Source, target))
                    instructions.Insert(store.StoreIndex, new CilInstruction(
                        target is GenericParameterSignature ? CilOpCodes.Unbox_Any : CilOpCodes.Castclass,
                        Expr.TypeToken(target)));
            }
            else if (store.Kind == Producer.Unresolved && store.BoxType is not null)
            {
                // The reinterpretation each load carried moves to
                // this store and stays visible there.
                instructions.Insert(store.StoreIndex, new CilInstruction(CilOpCodes.Call,
                    new MethodSpecification(intrinsics.Reinterpret,
                        new GenericInstanceMethodSignature([target]))));
                instructions.Insert(store.StoreIndex,
                    new CilInstruction(CilOpCodes.Box, Expr.TypeToken(store.BoxType)));
            }
        }
        foreach (var (box, call) in loads)
        {
            Nop(box);
            Nop(call);
        }
        foreach (var (zero, identity) in compareLoads)
        {
            if (zero is not null)
            {
                zero.OpCode = CilOpCodes.Ldnull;
                zero.Operand = null;
            }
            foreach (var ins in identity) Nop(ins);
        }
        local.VariableType = target;
        if (unresolved > 0)
            ShapeCounters.Hit(
                $"slot-witness-join:target={TargetCategory(target)}:loads{Math.Min(loads.Count, 8)}"
                + $":unresolved{Math.Min(unresolved, 8)}:forward{Math.Min(forwardingLoads, 8)}"
                + $":stores={StoreArms(stores, target)}");
        else
            ShapeCounters.Hit(
                $"slot-witness-retype:target={target.ElementType}:loads{Math.Min(loads.Count, 8)}"
                + $":stores{Math.Min(stores.Count, 8)}:forward{Math.Min(forwardingLoads, 8)}");
        return true;
    }

    private static string TargetCategory(TypeSignature target) =>
        target.FullName == "System.Type" ? "type"
        : target.ElementType.ToString().ToLowerInvariant();

    private static string StoreArms(List<StoreInfo> stores, TypeSignature target)
    {
        string Arm(StoreInfo s) => s.Kind switch
        {
            Producer.Zero => "zero",
            Producer.Unresolved when s.Form.Length > 0 => "relocated-" + s.Form,
            Producer.Unresolved => "unresolved",
            Producer.Reference when s.Source is not null
                && SignatureComparer.Default.Equals(s.Source, target) => "ref-exact",
            Producer.Reference when s.Source?.ElementType == ElementType.Object => "ref-object",
            Producer.Reference => "ref-other",
            _ => "other-" + s.Form,
        };
        return string.Join("+", stores.GroupBy(Arm).OrderBy(g => g.Key, StringComparer.Ordinal)
            .Select(g => $"{g.Key}{Math.Min(g.Count(), 8)}"));
    }

    private static StoreInfo ClassifyStore(CilMethodBody body, NativeIntrinsics intrinsics, int storeIndex,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero,
        CilLocalVariable local, int depth = 0)
    {
        var instructions = body.Instructions;
        StoreInfo Other(int producerIndex, string form) =>
            new(producerIndex, storeIndex, Producer.None, null, form, null);
        // A conversion or cast inserted before the store must not be
        // skippable by a jump straight to that store, and a jump into
        // a conversion would execute it on an unknown stack value.
        if (jumpTargets.Contains(instructions[storeIndex]))
            return Other(storeIndex - 1, "jump-target");
        var i = storeIndex - 1;
        while (i >= 0 && IsNumericConversion(instructions[i].OpCode.Code))
        {
            if (jumpTargets.Contains(instructions[i])) return Other(i, "jump-target");
            i--;
        }
        if (i < 0) return Other(-1, "none");
        var producer = instructions[i];
        var kind = ProducerKind(body, producer, module, parameters, isStatic, provenZero, out var source);
        if (kind == Producer.None && LoadLocalOf(body, producer) is { } spill
            && IsIntegerLocal(spill) && !ReferenceEquals(spill, local))
            kind = DominatingStoreKind(body, intrinsics, i, spill, module,
                parameters, isStatic, jumpTargets, graph, provenZero, out source, depth);
        if (kind != Producer.None)
            return new StoreInfo(i, storeIndex, kind, source, "", null);
        // Identity arithmetic over a proven reference or zero is
        // that value: the mask/addend and operation nop out at the
        // store rewrite, leaving the proven push.
        if (TryMatchIdentityArithmetic(body, i, jumpTargets,
                out var identityProven, out var identityNops))
        {
            var identityKind = ProducerKind(body, instructions[identityProven],
                module, parameters, isStatic, provenZero, out var identitySource);
            if (identityKind == Producer.None
                && LoadLocalOf(body, instructions[identityProven]) is { } identitySpill
                && IsIntegerLocal(identitySpill)
                && !ReferenceEquals(identitySpill, local))
                identityKind = DominatingStoreKind(body, intrinsics, identityProven,
                    identitySpill, module, parameters, isStatic, jumpTargets, graph,
                    provenZero, out identitySource, depth);
            if (identityKind is Producer.Reference or Producer.Zero)
                return new StoreInfo(identityProven, storeIndex, identityKind,
                    identitySource, "", null, identityNops);
        }
        if (IsUnresolvedCallProducer(body, intrinsics, producer, local, out var boxType)
            && TryBoxTypeAfterConversions(body, i, storeIndex, module, boxType, out var storeBoxType))
            return new StoreInfo(i, storeIndex, Producer.Unresolved, null, "", storeBoxType);
        // Any other proven-integer producer arm relocates the same
        // way: the conversion each load carried moves to this store
        // and stays visible there, converting exactly the bits the
        // loads converted. The producer form is kept for counters.
        if (!ReferenceEquals(LoadLocalOf(body, producer), local)
            && RelocatableProducerWidth(body, intrinsics, i, parameters, isStatic) is { } width
            && (width == ProducerWidth.Exact64 || storeIndex > i + 1)
            && TryBoxTypeAfterConversions(body, i, storeIndex, module, null, out var relocatedBoxType))
            return new StoreInfo(i, storeIndex, Producer.Unresolved, null,
                ProducerForm(body, producer), relocatedBoxType);
        return Other(i, ProducerForm(body, producer));
    }

    private enum ProducerWidth { Exact64, NarrowOrUnknown }

    private static ProducerWidth? SinglePushWidth(CilMethodBody body,
        NativeIntrinsics intrinsics, int index,
        IReadOnlyList<TypeSignature> parameters, bool isStatic) =>
        body.Instructions[index].OpCode.Code is CilCode.Add or CilCode.Sub
            or CilCode.Mul or CilCode.Div or CilCode.Div_Un or CilCode.Rem
            or CilCode.Rem_Un or CilCode.And or CilCode.Or or CilCode.Xor
            or CilCode.Shl or CilCode.Shr or CilCode.Shr_Un or CilCode.Neg
            or CilCode.Not or CilCode.Ceq or CilCode.Cgt or CilCode.Cgt_Un
            or CilCode.Clt or CilCode.Clt_Un
            ? null
            : RelocatableProducerWidth(body, intrinsics, index, parameters, isStatic);

    // Stack width of a store producer that proves an integer value:
    // exact 64-bit, or narrower/unknown integer arithmetic that only
    // relocates behind a 64-bit conversion (the conversion chain is
    // validated by TryBoxTypeAfterConversions). Reference, generic,
    // by-reference and floating producers prove no integer bits and
    // decline, as do address-of, token and duplicate forms whose
    // stack value this classification cannot name exactly.
    private static ProducerWidth? RelocatableProducerWidth(CilMethodBody body,
        NativeIntrinsics intrinsics, int producerIndex,
        IReadOnlyList<TypeSignature> parameters, bool isStatic)
    {
        var producer = body.Instructions[producerIndex];
        static ProducerWidth? OfElement(ElementType element) => element switch
        {
            ElementType.I8 or ElementType.U8 or ElementType.I or ElementType.U
                => ProducerWidth.Exact64,
            ElementType.Boolean or ElementType.Char or ElementType.I1 or ElementType.U1
                or ElementType.I2 or ElementType.U2 or ElementType.I4 or ElementType.U4
                => ProducerWidth.NarrowOrUnknown,
            _ => null,
        };
        switch (producer.OpCode.Code)
        {
            case CilCode.Ldc_I8:
                return ProducerWidth.Exact64;
            case CilCode.Ldc_I4 or CilCode.Ldc_I4_S or CilCode.Ldc_I4_M1
                or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2
                or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5
                or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8:
                return ProducerWidth.NarrowOrUnknown;
            case CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
                or CilCode.Ldloc_2 or CilCode.Ldloc_3:
                return LoadLocalOf(body, producer) is { } local
                    ? OfElement(local.VariableType.ElementType) : null;
            case CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1
                or CilCode.Ldarg_2 or CilCode.Ldarg_3:
            {
                if (producer.Operand is AsmResolver.DotNet.Collections.Parameter parameter)
                    return OfElement(parameter.ParameterType.ElementType);
                var parameterIndex = isStatic ? ArgumentIndex(producer) : ArgumentIndex(producer) - 1;
                return parameterIndex >= 0 && parameterIndex < parameters.Count
                    ? OfElement(parameters[parameterIndex].ElementType) : null;
            }
            case CilCode.Ldfld or CilCode.Ldsfld:
                return producer.Operand is IFieldDescriptor field
                    && field.Signature?.FieldType is { } fieldType
                    ? OfElement(fieldType.ElementType) : null;
            case CilCode.Call or CilCode.Callvirt:
            {
                if (producer.Operand is not IMethodDescriptor method) return null;
                if (ReferenceEquals(method, intrinsics.Asm)
                    || ReferenceEquals(method, intrinsics.CallNative))
                    return ProducerWidth.Exact64;
                if (method is MethodSpecification spec
                    && ReferenceEquals(spec.Method, intrinsics.Reinterpret)
                    && spec.Signature is GenericInstanceMethodSignature generic
                    && generic.TypeArguments.Count == 1)
                    return OfElement(generic.TypeArguments[0].ElementType);
                if (method.DeclaringType?.FullName == Accuracy.CilFeatures.IntrinsicTypeFullName)
                    return null;
                return method.Signature?.ReturnType is { } returnType
                    ? OfElement(returnType.ElementType) : null;
            }
            case CilCode.Ldlen:
                return ProducerWidth.Exact64;
            case CilCode.Ldelem_I8 or CilCode.Ldelem_I:
                return ProducerWidth.Exact64;
            case CilCode.Ldelem_I1 or CilCode.Ldelem_U1 or CilCode.Ldelem_I2
                or CilCode.Ldelem_U2 or CilCode.Ldelem_I4 or CilCode.Ldelem_U4:
                return ProducerWidth.NarrowOrUnknown;
            case CilCode.Ldelem or CilCode.Unbox_Any:
                return TypeOperandSignature(producer.Operand) is { } operandType
                    ? OfElement(operandType.ElementType) : null;
            case CilCode.Add or CilCode.Sub or CilCode.Mul or CilCode.Div
                or CilCode.Div_Un or CilCode.Rem or CilCode.Rem_Un
                or CilCode.And or CilCode.Or or CilCode.Xor
                or CilCode.Shl or CilCode.Shr or CilCode.Shr_Un:
                // Exact only when both operands are the immediately
                // preceding single pushes and both prove 64-bit;
                // any wider expression boundary is unproven here.
                return producerIndex >= 2
                    && SinglePushWidth(body, intrinsics, producerIndex - 2, parameters, isStatic) == ProducerWidth.Exact64
                    && SinglePushWidth(body, intrinsics, producerIndex - 1, parameters, isStatic) == ProducerWidth.Exact64
                    ? ProducerWidth.Exact64 : ProducerWidth.NarrowOrUnknown;
            case CilCode.Neg or CilCode.Not:
                return producerIndex >= 1
                    && SinglePushWidth(body, intrinsics, producerIndex - 1, parameters, isStatic) == ProducerWidth.Exact64
                    ? ProducerWidth.Exact64 : ProducerWidth.NarrowOrUnknown;
            case CilCode.Ceq or CilCode.Cgt or CilCode.Cgt_Un
                or CilCode.Clt or CilCode.Clt_Un:
                return ProducerWidth.NarrowOrUnknown;
            default:
                return null;
        }
    }

    // Control-flow predecessors of a body, rebuilt whenever a phase inserts instructions:
    // branch and switch targets plus fallthrough, with exception
    // handler and filter entries marked as unknown-entry (control
    // can arrive there from anywhere in the protected region, so a
    // reaching-store proof that crosses one proves nothing) and
    // the address-taken locals whose value a by-reference alias
    // could rewrite between any store and load.
    private sealed class BodyGraph
    {
        public required List<int>[] Predecessors { get; init; }
        public required HashSet<int> UnknownEntry { get; init; }
        public required HashSet<CilLocalVariable> AddressTaken { get; init; }

        public static BodyGraph Build(CilMethodBody body)
        {
            var instructions = body.Instructions;
            var index = new Dictionary<CilInstruction, int>(
                ReferenceEqualityComparer.Instance);
            for (var i = 0; i < instructions.Count; i++) index[instructions[i]] = i;
            var predecessors = new List<int>[instructions.Count];
            for (var i = 0; i < instructions.Count; i++) predecessors[i] = [];
            void Edge(int from, ICilLabel? label)
            {
                if (label is CilInstructionLabel { Instruction: { } target }
                    && index.TryGetValue(target, out var to))
                    predecessors[to].Add(from);
            }
            for (var i = 0; i < instructions.Count; i++)
            {
                var ins = instructions[i];
                if (ins.Operand is CilInstructionLabel label) Edge(i, label);
                else if (ins.Operand is CilInstructionLabel[] labels)
                    foreach (var entry in labels) Edge(i, entry);
                var fallsThrough = ins.OpCode.Code is not (
                    CilCode.Br or CilCode.Br_S or CilCode.Leave or CilCode.Leave_S
                    or CilCode.Ret or CilCode.Throw or CilCode.Rethrow
                    or CilCode.Endfinally or CilCode.Endfilter
                    or CilCode.Jmp);
                if (fallsThrough && i + 1 < instructions.Count)
                    predecessors[i + 1].Add(i);
            }
            var unknown = new HashSet<int>();
            foreach (var handler in body.ExceptionHandlers)
            {
                if (handler.HandlerStart is CilInstructionLabel { Instruction: { } hs }
                    && index.TryGetValue(hs, out var h)) unknown.Add(h);
                if (handler.FilterStart is CilInstructionLabel { Instruction: { } fs }
                    && index.TryGetValue(fs, out var f)) unknown.Add(f);
            }
            var addressTaken = new HashSet<CilLocalVariable>();
            foreach (var ins in instructions)
                if (ins.OpCode.Code is CilCode.Ldloca or CilCode.Ldloca_S
                    && ins.Operand is CilLocalVariable taken)
                    addressTaken.Add(taken);
            return new BodyGraph
            {
                Predecessors = predecessors,
                UnknownEntry = unknown,
                AddressTaken = addressTaken,
            };
        }
    }

    // Identity of the stores that can reach a load, by backward
    // control-flow search: every path to the load must last-write
    // the local with a proven zero or a proven reference (a path
    // with no write at all reads the zero-initialised local), the
    // local's address must never be taken, and no path may enter
    // through an exception handler. Zero arms beside reference
    // arms are null beside a reference, which a castclass already
    // expresses; mixed reference arms widen to object for the
    // same reason. Any other reaching store — unresolved call,
    // arithmetic, constant, asm — declines, whatever later stores
    // write. Bounded forwarding chains decline past the limit.
    private static Producer DominatingStoreKind(CilMethodBody body, NativeIntrinsics intrinsics,
        int loadIndex, CilLocalVariable local, ModuleDefinition module,
        IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero,
        out TypeSignature? source, int depth = 0)
    {
        source = null;
        Producer Decline(string reason)
        {
            if (depth == 0)
                ShapeCounters.Hit($"slot-witness-dominating-decline:{reason}");
            return Producer.None;
        }
        if (depth > 4) return Decline("depth");
        if (loadIndex < 0 || loadIndex >= graph.Predecessors.Length) return Decline("stale-graph");
        if (graph.AddressTaken.Contains(local)) return Decline("address-taken");
        var visited = new HashSet<int>();
        var stack = new Stack<int>(graph.Predecessors[loadIndex]);
        TypeSignature? reference = null;
        var sawReference = false;
        var sawZero = false;
        while (stack.Count > 0)
        {
            var i = stack.Pop();
            if (!visited.Add(i)) continue;
            var ins = body.Instructions[i];
            if (IsStoreTo(ins, body, local))
            {
                var store = ClassifyStore(body, intrinsics, i, module, parameters,
                    isStatic, jumpTargets, graph, provenZero, local, depth + 1);
                if (store.Kind == Producer.Zero) { sawZero = true; continue; }
                if (store.Kind == Producer.Reference && store.Source is not null)
                {
                    if (!sawReference) reference = store.Source;
                    else if (reference is not null
                        && !SignatureComparer.Default.Equals(reference, store.Source))
                        reference = module.CorLibTypeFactory.Object;
                    sawReference = true;
                    continue;
                }
                return Decline("store-"
                    + (store.Form.Length > 0 ? store.Form
                        : store.Kind.ToString().ToLowerInvariant())
                    + (store.Kind == Producer.Unresolved && store.Form.Length == 0
                        ? ":callname=" + CallNameClass(
                            CallNativeName(body, intrinsics, store.ProducerIndex))
                        : OperandDetail(body, store.ProducerIndex))
                    + AsmDeclineDetail(body, intrinsics, store.ProducerIndex, null, i));
            }
            if (graph.UnknownEntry.Contains(i)) return Decline("handler-entry");
            if (graph.Predecessors[i].Count == 0)
            {
                // A path with no write reads the initial local:
                // zero only when locals are zero-initialised.
                if (!body.InitializeLocals) return Decline("no-store");
                sawZero = true;
                continue;
            }
            foreach (var predecessor in graph.Predecessors[i])
                stack.Push(predecessor);
        }
        if (sawReference)
        {
            source = reference;
            return Producer.Reference;
        }
        return sawZero ? Producer.Zero : Decline("no-store");
    }

    // An unresolved-call result: the call itself, or a load of an
    // integer temp whose every store is such a call and whose address
    // is never taken. Anything else (asm, arithmetic, a managed call
    // returning an integer, a mixed temp) is not this arm.
    private static bool IsUnresolvedCallProducer(CilMethodBody body, NativeIntrinsics intrinsics,
        CilInstruction producer, CilLocalVariable local, out TypeSignature? boxType)
    {
        boxType = null;
        if (IsCallNative(intrinsics, producer)) return true;
        var temp = LoadLocalOf(body, producer);
        if (temp is null || ReferenceEquals(temp, local) || !IsIntegerLocal(temp)) return false;
        var stores = 0;
        for (var i = 0; i < body.Instructions.Count; i++)
        {
            if (IsAddressOf(body.Instructions[i], body, temp)) return false;
            if (!IsStoreTo(body.Instructions[i], body, temp)) continue;
            stores++;
            var j = i - 1;
            while (j >= 0 && IsNumericConversion(body.Instructions[j].OpCode.Code)) j--;
            if (j < 0 || !IsCallNative(intrinsics, body.Instructions[j])) return false;
        }
        if (stores == 0) return false;
        boxType = temp.VariableType;
        return true;
    }

    private static bool IsCallNative(NativeIntrinsics intrinsics, CilInstruction ins) =>
        ins.OpCode.Code == CilCode.Call && ReferenceEquals(ins.Operand, intrinsics.CallNative);

    // The stack type an unresolved arm carries into the store: the
    // producer's 64-bit integer type, narrowed only by a 64-bit
    // conversion. A truncating or floating conversion changes the
    // bits the load reinterpretation saw, so it declines.
    private static bool TryBoxTypeAfterConversions(CilMethodBody body, int producerIndex, int storeIndex,
        ModuleDefinition module, TypeSignature? producerType, out TypeSignature? boxType)
    {
        var corLib = module.CorLibTypeFactory;
        boxType = producerType?.ElementType switch
        {
            ElementType.U8 => corLib.UInt64,
            ElementType.I => corLib.IntPtr,
            ElementType.U => corLib.UIntPtr,
            _ => corLib.Int64,
        };
        for (var j = producerIndex + 1; j < storeIndex; j++)
        {
            boxType = body.Instructions[j].OpCode.Code switch
            {
                CilCode.Conv_I8 => corLib.Int64,
                CilCode.Conv_U8 => corLib.UInt64,
                CilCode.Conv_I => corLib.IntPtr,
                CilCode.Conv_U => corLib.UIntPtr,
                _ => null,
            };
            if (boxType is null) return false;
        }
        return true;
    }

    // ---- producer classification ----------------------------------------

    private enum Producer { None, Zero, Reference, Unresolved }

    private static Producer ProducerKind(CilMethodBody body, CilInstruction ins,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilLocalVariable> provenZero, out TypeSignature? source)
    {
        source = null;
        if (IsZeroConstant(ins)) return Producer.Zero;
        switch (ins.OpCode.Code)
        {
            case CilCode.Ldstr:
                source = module.CorLibTypeFactory.String;
                return Producer.Reference;
            case CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
                or CilCode.Ldloc_2 or CilCode.Ldloc_3:
            {
                var local = LoadLocalOf(body, ins);
                if (local is null) return Producer.None;
                // A reference-typed local is a reference producer
                // even when never stored (its value is then null);
                // proven-zero is the integer-spill case.
                if (ReferenceSource(local.VariableType, out source) == Producer.Reference)
                    return Producer.Reference;
                return provenZero.Contains(local) ? Producer.Zero : Producer.None;
            }
            case CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1
                or CilCode.Ldarg_2 or CilCode.Ldarg_3:
            {
                if (ins.Operand is AsmResolver.DotNet.Collections.Parameter parameter)
                    return ReferenceSource(parameter.ParameterType, out source);
                var index = ArgumentIndex(ins);
                var parameterIndex = isStatic ? index : index - 1;
                if (parameterIndex < 0 || parameterIndex >= parameters.Count) return Producer.None;
                return ReferenceSource(parameters[parameterIndex], out source);
            }
            case CilCode.Ldfld or CilCode.Ldsfld:
                return ins.Operand is IFieldDescriptor field
                    ? ReferenceSource(field.Signature?.FieldType, out source)
                    : Producer.None;
            case CilCode.Call or CilCode.Callvirt:
                return ins.Operand is IMethodDescriptor method
                    && method.DeclaringType?.FullName != Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? ReferenceSource(method.Signature?.ReturnType, out source)
                    : Producer.None;
            case CilCode.Newobj:
                // A value-type constructor produces a value, not a
                // reference; only a proven reference declaring type
                // counts, anything unresolved declines.
                return ins.Operand is IMethodDescriptor ctor
                    && ctor.DeclaringType is TypeDefinition { IsValueType: false } declaring
                    ? ReferenceSource(declaring.ToTypeSignature(false), out source)
                    : Producer.None;
            case CilCode.Castclass or CilCode.Isinst:
                return ReferenceSource(TypeOperandSignature(ins.Operand), out source);
            case CilCode.Ldelem_Ref:
                source = null;
                return Producer.None;
            case CilCode.Ldelem:
                return ReferenceSource(TypeOperandSignature(ins.Operand), out source);
            default:
                return Producer.None;
        }
    }

    private static TypeSignature? TypeOperandSignature(object? operand) => operand switch
    {
        TypeSpecification spec => spec.Signature,
        TypeDefinition def => def.ToTypeSignature(def.IsValueType),
        TypeReference reference => reference.ToTypeSignature(false),
        _ => null,
    };

    private static Producer ReferenceSource(TypeSignature? type, out TypeSignature? source)
    {
        source = null;
        if (type is null || type.IsValueType
            || type is ByReferenceTypeSignature or GenericParameterSignature
            || type.ElementType is ElementType.Ptr or ElementType.FnPtr)
            return Producer.None;
        source = type;
        return Producer.Reference;
    }

    // ---- proven-zero locals (transitive) --------------------------------

    private static HashSet<CilLocalVariable> ProvenZeroLocals(CilMethodBody body,
        HashSet<CilInstruction> jumpTargets)
    {
        var proven = new HashSet<CilLocalVariable>();
        if (!body.InitializeLocals) return proven;
        var instructions = body.Instructions;
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var local in body.LocalVariables)
            {
                if (proven.Contains(local)) continue;
                var ok = true;
                for (var i = 0; i < instructions.Count && ok; i++)
                {
                    if (IsAddressOf(instructions[i], body, local)) { ok = false; break; }
                    if (!IsStoreTo(instructions[i], body, local)) continue;
                    if (jumpTargets.Contains(instructions[i])) { ok = false; break; }
                    var j = i - 1;
                    while (j >= 0 && IsNumericConversion(instructions[j].OpCode.Code))
                    {
                        if (jumpTargets.Contains(instructions[j])) { ok = false; break; }
                        j--;
                    }
                    if (!ok || j < 0) { ok = false; break; }
                    var producer = instructions[j];
                    if (IsZeroConstant(producer)) continue;
                    var source = LoadLocalOf(body, producer);
                    if (source is null || !proven.Contains(source)) ok = false;
                }
                if (ok) { proven.Add(local); changed = true; }
            }
        }
        return proven;
    }

    // Sub-shape of a consumer behind a declined reinterpretation,
    // counters only: the next opcode forms and, when the consumer
    // pushes a constant, its value class. This ranks which
    // comparison or mask shapes a proof could ever cover (a zero
    // constant behind a branch form, a nonzero sentinel, a mask)
    // without any identifier entering a counter key.
    private static string ConsumerDetail(CilMethodBody body, int consumerIndex)
    {
        var instructions = body.Instructions;
        if (consumerIndex >= instructions.Count) return "";
        var forms = string.Join("-", Enumerable.Range(consumerIndex, 4)
            .Where(k => k < instructions.Count)
            .Select(k => instructions[k].OpCode.Code.ToString().ToLowerInvariant()));
        var detail = $":following={forms}";
        if (ConstantValue(instructions[consumerIndex]) is { } value)
            detail += ":const=" + (value == 0 ? "zero"
                : value == -1 ? "neg1"
                : value is > 0 and <= 0x100 ? $"small{value:x}"
                : value is < 0 and >= -0x100 ? $"negsmall{-value:x}"
                : (value & (value - 1)) == 0 ? "pow2"
                : (value & (value + 1)) == 0 ? "mask"
                : value > 0 ? "large" : "neglarge");
        return detail;
    }

    // Comparison forms whose result against zero depends only on
    // whether the bits are zero: equality and unsigned order, in
    // both the value (ceq/clt.un/cgt.un) and branch (beq/bne.un/
    // bgt.un/ble.un) spellings. Signed order tests the sign bit
    // and is not a null test.
    private static bool IsNullCompareOpcode(CilCode code) => code is
        CilCode.Ceq or CilCode.Clt_Un or CilCode.Cgt_Un
        or CilCode.Beq or CilCode.Beq_S or CilCode.Bne_Un or CilCode.Bne_Un_S
        or CilCode.Bgt_Un or CilCode.Bgt_Un_S or CilCode.Ble_Un or CilCode.Ble_Un_S;

    // A reference whose bits are only tested against zero (branch
    // truthiness, equality, unsigned order) is exactly a null test:
    // the reinterpretation to an integer kind carries no identity
    // the comparison uses. A width-preserving conversion or an
    // all-ones mask in between changes no bit the test reads.
    // Signed order, a nonzero constant, and any other mask or
    // arithmetic consumer decline. On a match, the identity
    // instructions to nop and the zero constant to respell as
    // ldnull (when the test pushes one) are returned; nothing is
    // rewritten here, so a join load can record the same match and
    // apply it only when the whole local retypes.
    private static bool TryMatchNullTest(CilMethodBody body, int start,
        HashSet<CilInstruction> jumpTargets, bool allowNarrowTruthiness,
        out CilInstruction? zero, out List<CilInstruction> identity)
    {
        zero = null;
        identity = [];
        var instructions = body.Instructions;
        if (start >= instructions.Count) return false;
        var consumer = instructions[start];
        if (consumer.OpCode.Code is CilCode.Brtrue or CilCode.Brtrue_S
            or CilCode.Brfalse or CilCode.Brfalse_S)
            return true;
        var test = start;
        if (consumer.OpCode.Code is CilCode.Conv_I8 or CilCode.Conv_U8
                or CilCode.Conv_I or CilCode.Conv_U
            && !jumpTargets.Contains(consumer))
        {
            identity.Add(consumer);
            test = start + 1;
        }
        else if (allowNarrowTruthiness
            && consumer.OpCode.Code is CilCode.Conv_I4 or CilCode.Conv_U4
            && !jumpTargets.Contains(consumer)
            && start + 1 < instructions.Count
            && instructions[start + 1].OpCode.Code is CilCode.Brtrue or CilCode.Brtrue_S
                or CilCode.Brfalse or CilCode.Brfalse_S)
        {
            identity.Add(consumer);
            return true;
        }
        else if (IsAllOnesConstant(consumer)
            && !jumpTargets.Contains(consumer)
            && start + 1 < instructions.Count
            && instructions[start + 1].OpCode.Code == CilCode.And
            && !jumpTargets.Contains(instructions[start + 1]))
        {
            identity.Add(consumer);
            identity.Add(instructions[start + 1]);
            test = start + 2;
        }
        if (test < instructions.Count
            && instructions[test].OpCode.Code is CilCode.Brtrue or CilCode.Brtrue_S
                or CilCode.Brfalse or CilCode.Brfalse_S)
            return true;
        if (test + 1 < instructions.Count
            && IsZeroConstant(instructions[test])
            && instructions[test].OpCode.Code != CilCode.Ldnull
            && !jumpTargets.Contains(instructions[test])
            && IsNullCompareOpcode(instructions[test + 1].OpCode.Code)
            && !jumpTargets.Contains(instructions[test + 1]))
        {
            zero = instructions[test];
            return true;
        }
        identity = [];
        return false;
    }

    private static bool TryCompareWitness(CilMethodBody body, int callIndex,
        HashSet<CilInstruction> jumpTargets)
    {
        if (!TryMatchNullTest(body, callIndex + 1, jumpTargets,
                allowNarrowTruthiness: true, out var zero, out var identity))
            return false;
        foreach (var ins in identity) Nop(ins);
        if (zero is not null)
        {
            zero.OpCode = CilOpCodes.Ldnull;
            zero.Operand = null;
        }
        return true;
    }

    // Proven-zero loads consumed directly by a reference slot other
    // than a reinterpretation: castclass/isinst of null is null, and
    // storing/throwing the proven zero is storing/throwing null.
    private static int RewriteProvenZeroConsumptions(CilMethodBody body,
        NativeIntrinsics intrinsics, ModuleDefinition module,
        IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, BodyGraph graph, HashSet<CilLocalVariable> provenZero)
    {
        var instructions = body.Instructions;
        var rewritten = 0;
        for (var i = 0; i + 1 < instructions.Count; i++)
        {
            var load = instructions[i];
            var local = LoadLocalOf(body, load);
            if (local is null || !provenZero.Contains(local)
                && !(IsIntegerLocal(local)
                    && DominatingStoreKind(body, intrinsics, i, local, module,
                        parameters, isStatic, jumpTargets, graph, provenZero, out _)
                        == Producer.Zero))
                continue;
            var consumer = instructions[i + 1];
            if (jumpTargets.Contains(consumer)) continue;
            var witnessed = consumer.OpCode.Code switch
            {
                CilCode.Castclass or CilCode.Isinst or CilCode.Throw => true,
                CilCode.Stfld or CilCode.Stsfld => consumer.Operand is IFieldDescriptor field
                    && field.Signature?.FieldType is { IsValueType: false } fieldType
                    && fieldType is not ByReferenceTypeSignature,
                CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1
                    or CilCode.Stloc_2 or CilCode.Stloc_3 =>
                    StoreLocalOf(body, consumer)?.VariableType is { IsValueType: false } localType
                    && localType is not ByReferenceTypeSignature,
                _ => false,
            };
            if (!witnessed) continue;
            load.OpCode = CilOpCodes.Ldnull;
            load.Operand = null;
            if (consumer.OpCode.Code is CilCode.Castclass or CilCode.Isinst)
                Nop(consumer);
            rewritten++;
            ShapeCounters.Hit($"slot-witness-null-consumer:{consumer.OpCode.Code.ToString().ToLowerInvariant()}");
        }
        return rewritten;
    }

    // ---- pattern helpers --------------------------------------------------

    private static bool TryMatchReinterpret(CilMethodBody body, NativeIntrinsics intrinsics,
        int producerIndex, out CilInstruction? box, out CilInstruction call, out TypeSignature? target)
    {
        box = null;
        call = null!;
        target = null;
        var instructions = body.Instructions;
        var next = producerIndex + 1;
        if (next < instructions.Count && instructions[next].OpCode.Code == CilCode.Box)
        {
            box = instructions[next];
            next++;
        }
        if (next >= instructions.Count) return false;
        var candidate = instructions[next];
        if (candidate.OpCode.Code != CilCode.Call
            || candidate.Operand is not MethodSpecification spec
            || !ReferenceEquals(spec.Method, intrinsics.Reinterpret)
            || spec.Signature is not GenericInstanceMethodSignature generic
            || generic.TypeArguments.Count != 1)
            return false;
        call = candidate;
        target = generic.TypeArguments[0];
        return true;
    }

    private static string ProducerForm(CilMethodBody body, CilInstruction ins)
    {
        var local = LoadLocalOf(body, ins);
        if (local is not null)
            return $"ldloc-{local.VariableType.ElementType}";
        return ins.OpCode.Code switch
        {
            CilCode.Call or CilCode.Callvirt => ins.Operand is IMethodDescriptor m
                ? m.DeclaringType?.FullName == Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? $"intrinsic-{m.Name}"
                    : $"call-{m.Signature?.ReturnType?.ElementType}"
                : "call-unknown",
            CilCode.Ldfld or CilCode.Ldsfld => ins.Operand is IFieldDescriptor f
                ? $"field-{f.Signature?.FieldType?.ElementType}" : "field-unknown",
            var code => code.ToString().ToLowerInvariant(),
        };
    }

    // Sub-form of a declined direct producer, counters only: an
    // unresolved call by the fixed runtime-API name class of its
    // name argument (any other name stays anonymous), an integer
    // spill load by the classified arms of every store to the
    // local, an arithmetic producer by its operand forms, and a
    // constant by value class. This ranks which producer identity
    // a proof could ever cover; no identifier enters a counter key.
    private static string ProducerDeclineDetail(CilMethodBody body, NativeIntrinsics intrinsics,
        int producerIndex, ModuleDefinition module, IReadOnlyList<TypeSignature> parameters,
        bool isStatic, HashSet<CilInstruction> jumpTargets, BodyGraph graph,
        HashSet<CilLocalVariable> provenZero, TypeSignature target, int consumerIndex)
    {
        var instructions = body.Instructions;
        var producer = instructions[producerIndex];
        var consumer = consumerIndex < instructions.Count
            ? instructions[consumerIndex].OpCode.Code.ToString().ToLowerInvariant() : "end";
        if (IsCallNative(intrinsics, producer))
        {
            var nameClass = "noname";
            for (var j = producerIndex - 1; j >= Math.Max(0, producerIndex - 16); j--)
            {
                if (instructions[j].OpCode.Code != CilCode.Ldstr) continue;
                var name = instructions[j].Operand as string ?? "";
                nameClass = CallNameClass(name);
                break;
            }
            return $":callname={nameClass}:consumer={consumer}";
        }
        if (LoadLocalOf(body, producer) is { } local && IsIntegerLocal(local))
        {
            var arms = new List<string>();
            for (var j = 0; j < instructions.Count; j++)
            {
                if (!IsStoreTo(instructions[j], body, local)) continue;
                var store = ClassifyStore(body, intrinsics, j, module, parameters,
                    isStatic, jumpTargets, graph, provenZero, local, depth: 1);
                arms.Add(store.Kind switch
                {
                    Producer.Zero => "zero",
                    Producer.Unresolved => "unresolved-"
                        + CallNameClass(CallNativeName(body, intrinsics, store.ProducerIndex)),
                    Producer.Reference => "ref",
                    _ => "other-" + store.Form
                        + OperandDetail(body, store.ProducerIndex),
                });
            }
            var summary = arms.Count == 0 ? "none"
                : string.Join("+", arms.GroupBy(a => a).OrderBy(g => g.Key, StringComparer.Ordinal)
                    .Select(g => $"{g.Key}{Math.Min(g.Count(), 8)}"));
            var following = string.Join("-", Enumerable.Range(consumerIndex, 4)
                .Where(k => k < instructions.Count)
                .Select(k => instructions[k].OpCode.Code.ToString().ToLowerInvariant()));
            return $":stores={summary}:consumer={consumer}:following={following}";
        }
        if (producer.OpCode.Code is CilCode.Add or CilCode.Sub or CilCode.Or
            or CilCode.And or CilCode.Xor or CilCode.Conv_I or CilCode.Conv_I8
            or CilCode.Conv_U or CilCode.Conv_U8 or CilCode.Ldc_I8 or CilCode.Ldc_I4)
            return OperandDetail(body, producerIndex) + $":consumer={consumer}";
        if (target.IsValueType)
        {
            var source = producer.OpCode.Code switch
            {
                CilCode.Ldfld or CilCode.Ldsfld =>
                    (producer.Operand as IFieldDescriptor)?.Signature?.FieldType,
                _ => LoadLocalOf(body, producer)?.VariableType,
            };
            if (source is not null)
            {
                var definition = (source as GenericInstanceTypeSignature)?.GenericType
                    as TypeDefinition ?? source.ToTypeDefOrRef() as TypeDefinition;
                var fields = definition?.Fields.Where(f => !f.IsStatic).ToList();
                var relation = target is GenericInstanceTypeSignature
                        { GenericType.FullName: "System.Nullable`1" } nullable
                        && nullable.TypeArguments.Count == 1
                        && SignatureComparer.Default.Equals(nullable.TypeArguments[0], source)
                    ? "nullable-of-source"
                    : fields is { Count: 1 }
                        && SignatureComparer.Default.Equals(fields[0].Signature?.FieldType, target)
                    ? "single-field-target"
                    : fields is { Count: 1 } ? "single-field-other"
                    : "multi-field";
                return $":value-relation={relation}"
                    + $":srcfields={(fields is null ? "unresolved" : Math.Min(fields.Count, 8).ToString())}"
                    + $":consumer={consumer}";
            }
        }
        return "";
    }

    // Fixed-vocabulary call name classes for counters: runtime-API
    // names are fixed vocabulary, other export names stay anonymous
    // beyond a generic prefix class.
    private static string CallNameClass(string name) =>
        name.Length == 0 ? "noname"
        : name.StartsWith("sub_", StringComparison.Ordinal) ? "sub"
        : name.StartsWith("arm64_indirect", StringComparison.Ordinal) ? "indirect"
        : name.StartsWith("arm64_tail", StringComparison.Ordinal) ? "tail"
        : name.StartsWith("il2cpp_", StringComparison.Ordinal) ? name
        : name.Contains("memcpy", StringComparison.Ordinal)
            || name.Contains("memmove", StringComparison.Ordinal)
            || name.Contains("memset", StringComparison.Ordinal)
            || name.Contains("memcmp", StringComparison.Ordinal) ? "copy"
        : name.Contains("malloc", StringComparison.Ordinal)
            || name.Contains("calloc", StringComparison.Ordinal)
            || name.Contains("realloc", StringComparison.Ordinal)
            || name.Contains("free", StringComparison.Ordinal) ? "alloc"
        : name.Contains("strlen", StringComparison.Ordinal)
            || name.Contains("strcpy", StringComparison.Ordinal)
            || name.Contains("strcmp", StringComparison.Ordinal)
            || name.Contains("strcat", StringComparison.Ordinal) ? "cstring"
        : name.StartsWith("pthread_", StringComparison.Ordinal) ? "pthread"
        : name.StartsWith("__cxa", StringComparison.Ordinal) ? "cxa"
        : name.StartsWith("mono_", StringComparison.Ordinal) ? "mono"
        : name.StartsWith("_Z", StringComparison.Ordinal) ? "mangled"
        : name.StartsWith("Java_", StringComparison.Ordinal) ? "jni"
        : name.StartsWith("gl", StringComparison.Ordinal)
            || name.StartsWith("egl", StringComparison.Ordinal) ? "gl"
        : name.StartsWith("__", StringComparison.Ordinal) ? "dunder"
        : name.Contains("string", StringComparison.OrdinalIgnoreCase) ? "word-string"
        : name.Contains("object", StringComparison.OrdinalIgnoreCase) ? "word-object"
        : name.Contains("class", StringComparison.OrdinalIgnoreCase) ? "word-class"
        : name.Contains("array", StringComparison.OrdinalIgnoreCase) ? "word-array"
        : name.Contains("exception", StringComparison.OrdinalIgnoreCase) ? "word-exception"
        : name.Contains("thread", StringComparison.OrdinalIgnoreCase) ? "word-thread"
        : name.Contains("unity", StringComparison.OrdinalIgnoreCase) ? "word-unity"
        : name.Contains("android", StringComparison.OrdinalIgnoreCase) ? "word-android"
        : "other-export";

    private static string CallNativeName(CilMethodBody body, NativeIntrinsics intrinsics,
        int producerIndex)
    {
        var instructions = body.Instructions;
        if (producerIndex < 0 || producerIndex >= instructions.Count
            || !IsCallNative(intrinsics, instructions[producerIndex]))
            return "";
        for (var j = producerIndex - 1; j >= Math.Max(0, producerIndex - 16); j--)
            if (instructions[j].OpCode.Code == CilCode.Ldstr)
                return instructions[j].Operand as string ?? "";
        return "";
    }

    // Operand forms behind an arithmetic or constant producer:
    // constant value classes and producer forms only.
    private static string OperandDetail(CilMethodBody body, int index)
    {
        if (index < 0 || index >= body.Instructions.Count) return "";
        var ins = body.Instructions[index];
        string Operand(int at)
        {
            if (at < 0) return "none";
            var operand = body.Instructions[at];
            if (ConstantValue(operand) is { } value)
                return value == 0 ? "const0"
                    : value is > 0 and <= 0x100 ? $"const{value:x}"
                    : value is < 0 and >= -0x100 ? $"constneg{-value:x}"
                    : value is > 0x100 and < 0x10000000 ? "constaddr"
                    : value > 0 ? "constlarge" : "constneglarge";
            return ProducerForm(body, operand);
        }
        return ins.OpCode.Code switch
        {
            CilCode.Add or CilCode.Sub or CilCode.Or or CilCode.And or CilCode.Xor
                => $"[{Operand(index - 2)},{Operand(index - 1)}]",
            CilCode.Conv_I or CilCode.Conv_I8 or CilCode.Conv_U or CilCode.Conv_U8
                => $"[{Operand(index - 1)}]",
            CilCode.Ldc_I8 or CilCode.Ldc_I4 => $"[{Operand(index)}]",
            _ => "",
        };
    }

    private static long? ConstantValue(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldc_I4_0 => 0, CilCode.Ldc_I4_1 => 1, CilCode.Ldc_I4_2 => 2,
        CilCode.Ldc_I4_3 => 3, CilCode.Ldc_I4_4 => 4, CilCode.Ldc_I4_5 => 5,
        CilCode.Ldc_I4_6 => 6, CilCode.Ldc_I4_7 => 7, CilCode.Ldc_I4_8 => 8,
        CilCode.Ldc_I4_M1 => -1,
        CilCode.Ldc_I4 => ins.Operand is int i32 ? i32 : null,
        CilCode.Ldc_I4_S => ins.Operand is sbyte sb ? sb : null,
        CilCode.Ldc_I8 => ins.Operand is long i64 ? i64 : null,
        _ => null,
    };

    // Generic payload class of a declined asm producer, for the
    // opt-in shape counters only: the payload text itself (which can
    // carry identifiers) never enters a counter key, only its form,
    // whether an allocation payload names exactly the target slot
    // type, and the form of the consumer behind the reinterpretation.
    // This ranks which asm shapes a proof could ever cover instead of
    // treating every asm result as one undifferentiated bucket.
    private static string AsmDeclineDetail(CilMethodBody body, NativeIntrinsics intrinsics,
        int producerIndex, TypeSignature? target, int consumerIndex)
    {
        var instructions = body.Instructions;
        if (producerIndex <= 0
            || instructions[producerIndex].Operand is not IMethodDescriptor method
            || !ReferenceEquals(method, intrinsics.Asm)
            || instructions[producerIndex - 1].OpCode.Code != CilCode.Ldstr
            || instructions[producerIndex - 1].Operand is not string payload)
            return "";
        var consumer = consumerIndex < instructions.Count
            ? instructions[consumerIndex].OpCode.Code.ToString().ToLowerInvariant()
            : "end";
        var namesTarget = payload.StartsWith("il2cpp_codegen_object_new(", StringComparison.Ordinal)
            && payload.EndsWith(")", StringComparison.Ordinal)
            && target is not null && payload[26..^1] == target.FullName;
        return $":asm={AsmPayloadClass(payload)}"
            + (namesTarget ? ":names-target=yes" : "")
            + AsmPayloadDetail(body, payload, target)
            + $":prev={(producerIndex >= 2 ? ProducerForm(body, instructions[producerIndex - 2]) : "start")}"
            + $":consumer={consumer}"
            + FollowingForms(body, intrinsics, payload, consumerIndex);
    }

    private static string AsmPayloadClass(string payload) =>
        payload.StartsWith("il2cpp_codegen_object_new(", StringComparison.Ordinal) ? "object-new"
        : payload.StartsWith("*(", StringComparison.Ordinal) ? "deref"
        : payload.StartsWith("stack[", StringComparison.Ordinal)
            || payload.StartsWith("&stack[", StringComparison.Ordinal) ? "stack"
        : payload.StartsWith("global_", StringComparison.Ordinal) ? "global"
        : payload.StartsWith("unhandled:", StringComparison.Ordinal) ? "unhandled"
        : payload.StartsWith("arm64_cond", StringComparison.Ordinal) ? "cond"
        : payload.StartsWith("stack_arg", StringComparison.Ordinal) ? "stack-arg"
        : payload.Length > 3 && payload.StartsWith("arg", StringComparison.Ordinal)
            && payload[3..].All(char.IsDigit) ? "arg"
        : payload.Length is >= 2 and <= 4
            && payload[0] is 'x' or 'v' or 'w' or 'd' or 's' or 'q'
            && payload[1..].All(char.IsDigit) ? "register"
        : payload.StartsWith("&", StringComparison.Ordinal) ? "address-of"
        : payload.Contains('(') ? "call-shape"
        : payload.Contains(' ') ? "instruction"
        : "bare-id";

    // Sub-form of a declined asm payload, counters only: an
    // allocation payload by the category of type it names (delegate,
    // abstract and interface allocations have no uninitialized-object
    // form, a concrete one does), a dereference by the form of its
    // base and offset class, and a register read by register class.
    private static string AsmPayloadDetail(CilMethodBody body, string payload, TypeSignature? target)
    {
        switch (AsmPayloadClass(payload))
        {
            case "object-new":
            {
                var definition = (target as GenericInstanceTypeSignature)?.GenericType as TypeDefinition
                    ?? target?.ToTypeDefOrRef() as TypeDefinition;
                var category = target?.FullName == "System.String" ? "string"
                    : target is SzArrayTypeSignature or ArrayTypeSignature ? "array"
                    : definition is null && IsFrameworkDelegateName(target, payload) ? "framework-delegate"
                    : definition is null ? "unresolved"
                    : definition.BaseType?.FullName == "System.MulticastDelegate" ? "delegate"
                    : definition.IsInterface ? "interface"
                    : definition.IsAbstract ? "abstract"
                    : "concrete";
                return $":alloc={category}"
                    + (target is not null && ContainsGenericParameter(target) ? ":open-generic=yes" : "");
            }
            case "deref":
            {
                var inner = payload[2..].TrimEnd(')');
                var plus = inner.LastIndexOf("+0x", StringComparison.Ordinal);
                var baseForm = plus >= 0 ? inner[..plus].TrimEnd() : inner;
                var offset = plus >= 0
                    && long.TryParse(inner[(plus + 3)..].Trim(),
                        System.Globalization.NumberStyles.HexNumber, null, out var parsed)
                    ? parsed : -1;
                var baseClass = baseForm.StartsWith("V_", StringComparison.Ordinal)
                        && baseForm[2..].All(char.IsDigit) ? "local"
                    : baseForm.EndsWith("Expr", StringComparison.Ordinal)
                        && baseForm.All(char.IsLetter) ? baseForm[..^4].ToLowerInvariant()
                    : baseForm.Contains("::", StringComparison.Ordinal) ? "field"
                    : baseForm.Contains("TypeInfo", StringComparison.Ordinal)
                        || baseForm.Contains("static_fields", StringComparison.Ordinal) ? "marker"
                    : AsmPayloadClass(baseForm);
                var localType = baseClass == "local"
                        && int.TryParse(baseForm[2..], out var localIndex)
                        && body.LocalVariables.FirstOrDefault(
                            l => l.Index == localIndex) is { } derefLocal
                    ? $":deref-localtype={derefLocal.VariableType.ElementType}"
                    : baseClass == "local" ? ":deref-localtype=unresolved" : "";
                return $":deref-base={baseClass}"
                    + $":deref-offset={(offset < 0 ? "none" : offset == 0 ? "zero" : offset <= 0x40 ? "small" : "large")}"
                    + localType;
            }
            case "register":
            {
                var number = int.TryParse(payload[1..], out var n) ? n : -1;
                var registerClass = payload[0] != 'x' ? "vector"
                    : number <= 7 ? "arg"
                    : number is >= 19 and <= 28 ? "callee-saved"
                    : "caller-saved";
                return $":register={registerClass}"
                    + (payload[0] == 'x' && number >= 0
                        ? $":regnum={Math.Min(number, 30)}" : "");
            }
            default:
                return "";
        }
    }

    // Framework delegate type names are fixed vocabulary; any other
    // unresolved allocation type stays anonymous in counters.
    private static bool IsFrameworkDelegateName(TypeSignature? target, string payload)
    {
        var name = (target as GenericInstanceTypeSignature)?.GenericType.FullName
            ?? target?.FullName
            ?? (payload.EndsWith(")", StringComparison.Ordinal) ? payload[26..^1] : payload);
        var tick = name.IndexOf('<');
        if (tick >= 0) name = name[..tick];
        return name is "System.Action" or "System.Func" or "System.Predicate"
            or "System.Comparison" or "System.Converter" or "System.EventHandler"
            || name.StartsWith("System.Action`", StringComparison.Ordinal)
            || name.StartsWith("System.Func`", StringComparison.Ordinal);
    }

    // Opcode forms following an allocation store, counters only:
    // whether the inlined constructor body that follows an allocation
    // is visible as field stores / calls on the allocation local, or
    // only as further residue. Generic opcode names only.
    private static string FollowingForms(CilMethodBody body, NativeIntrinsics intrinsics,
        string payload, int consumerIndex)
    {
        if (AsmPayloadClass(payload) != "object-new"
            || consumerIndex >= body.Instructions.Count
            || StoreLocalOf(body, body.Instructions[consumerIndex]) is not { } local)
            return "";
        var forms = new List<string>();
        for (var i = consumerIndex + 1;
             i < body.Instructions.Count && i <= consumerIndex + 24 && forms.Count < 8; i++)
        {
            var ins = body.Instructions[i];
            var form = ins.OpCode.Code switch
            {
                CilCode.Stfld => "stfld",
                CilCode.Call or CilCode.Callvirt => ins.Operand is IMethodDescriptor m
                    && ReferenceEquals(m, intrinsics.Stmt) ? "stmt"
                    : ins.Operand is IMethodDescriptor ctor && ctor.Name == ".ctor" ? "ctor-call"
                    : "call",
                _ => null,
            };
            if (form is not null && (forms.Count == 0 || forms[^1] != form))
                forms.Add(form);
            if (IsLoadOf(ins, body, local) && forms.Count == 0)
                forms.Add("load-alloc");
        }
        return forms.Count == 0 ? ":following=none" : $":following={string.Join("-", forms)}";
    }

    private static bool ContainsGenericParameter(TypeSignature type) => type switch
    {
        GenericParameterSignature => true,
        GenericInstanceTypeSignature generic =>
            generic.TypeArguments.Any(ContainsGenericParameter),
        SzArrayTypeSignature array => ContainsGenericParameter(array.BaseType),
        ByReferenceTypeSignature byRef => ContainsGenericParameter(byRef.BaseType),
        _ => false,
    };

    private static bool IsIntegerLocal(CilLocalVariable local) =>
        local.VariableType.ElementType is ElementType.I8 or ElementType.U8
            or ElementType.I or ElementType.U;

    private static CilLocalVariable? LocalAt(CilMethodBody body, int index) =>
        index >= 0 && index < body.LocalVariables.Count ? body.LocalVariables[index] : null;

    private static CilLocalVariable? LoadLocalOf(CilMethodBody body, CilInstruction ins) =>
        ins.OpCode.Code switch
        {
            CilCode.Ldloc or CilCode.Ldloc_S => ins.Operand as CilLocalVariable,
            CilCode.Ldloc_0 => LocalAt(body, 0),
            CilCode.Ldloc_1 => LocalAt(body, 1),
            CilCode.Ldloc_2 => LocalAt(body, 2),
            CilCode.Ldloc_3 => LocalAt(body, 3),
            _ => null,
        };

    private static CilLocalVariable? StoreLocalOf(CilMethodBody body, CilInstruction ins) =>
        ins.OpCode.Code switch
        {
            CilCode.Stloc or CilCode.Stloc_S => ins.Operand as CilLocalVariable,
            CilCode.Stloc_0 => LocalAt(body, 0),
            CilCode.Stloc_1 => LocalAt(body, 1),
            CilCode.Stloc_2 => LocalAt(body, 2),
            CilCode.Stloc_3 => LocalAt(body, 3),
            _ => null,
        };

    private static bool IsLoadOf(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ReferenceEquals(LoadLocalOf(body, ins), local);

    private static bool IsStoreTo(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ReferenceEquals(StoreLocalOf(body, ins), local);

    private static bool IsAddressOf(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ins.OpCode.Code is CilCode.Ldloca or CilCode.Ldloca_S
        && ReferenceEquals(ins.Operand as CilLocalVariable, local);

    private static int ArgumentIndex(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldarg_0 => 0,
        CilCode.Ldarg_1 => 1,
        CilCode.Ldarg_2 => 2,
        CilCode.Ldarg_3 => 3,
        _ => ins.Operand is int index ? index : -1,
    };

    private static HashSet<CilInstruction> JumpTargets(CilMethodBody body)
    {
        var targets = new HashSet<CilInstruction>();
        void Add(ICilLabel? label)
        {
            if (label is CilInstructionLabel { Instruction: { } instruction }) targets.Add(instruction);
        }
        foreach (var ins in body.Instructions)
        {
            if (ins.Operand is CilInstructionLabel label) Add(label);
            else if (ins.Operand is CilInstructionLabel[] labels)
                foreach (var entry in labels) Add(entry);
        }
        foreach (var handler in body.ExceptionHandlers)
        {
            Add(handler.TryStart);
            Add(handler.TryEnd);
            Add(handler.HandlerStart);
            Add(handler.HandlerEnd);
            Add(handler.FilterStart);
        }
        return targets;
    }

    private static bool IsNumericConversion(CilCode code) => code is
        CilCode.Conv_I or CilCode.Conv_U or CilCode.Conv_I1 or CilCode.Conv_U1
        or CilCode.Conv_I2 or CilCode.Conv_U2 or CilCode.Conv_I4 or CilCode.Conv_U4
        or CilCode.Conv_I8 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8
        or CilCode.Conv_R_Un;

    private static bool IsZeroConstant(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldnull or CilCode.Ldc_I4_0 => true,
        CilCode.Ldc_I4 => ins.Operand is int i32 && i32 == 0,
        CilCode.Ldc_I4_S => ins.Operand is sbyte sb && sb == 0,
        CilCode.Ldc_I8 => ins.Operand is long i64 && i64 == 0,
        CilCode.Ldc_R4 => ins.Operand is float f && BitConverter.SingleToInt32Bits(f) == 0,
        CilCode.Ldc_R8 => ins.Operand is double d && BitConverter.DoubleToInt64Bits(d) == 0,
        _ => false,
    };

    private static void Nop(CilInstruction? ins)
    {
        if (ins is null) return;
        ins.OpCode = CilOpCodes.Nop;
        ins.Operand = null;
    }

    private static void ReplaceWith(CilInstruction ins, CilOpCode opCode, object operand)
    {
        ins.OpCode = opCode;
        ins.Operand = operand;
    }
}
