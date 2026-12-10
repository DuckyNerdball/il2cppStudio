using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// When an open generic method body is lifted by borrowing a concrete generic instantiation (donor),
/// maps the donor's concrete type arguments back to the open generic parameters (<c>!0</c>, <c>!!0</c>) across
/// locals, member references, generic instantiations, and type tokens.
/// </summary>
internal static class GenericBodyReparameterizer
{
    public static void Apply(
        CilMethodBody body, ModuleDefinition module, Il2CppRegistration reg, StubAssemblyBuilder stubs, int donorSpecIndex,
        MethodDefinition? method = null)
    {
        if ((uint)donorSpecIndex >= (uint)reg.MethodSpecs.Count) return;
        var spec = reg.MethodSpecs[donorSpecIndex];
        var rules = new List<(TypeSignature Concrete, TypeSignature OpenParam)>();
        // An erased slot (shared generic code) arrives as System.Object. It only means the open parameter when that
        // parameter is typed, which is what separates it from a genuine object in the same body.
        var typedObjectSlots = new List<GenericParameterSignature>();
        var erasedArrayRules = new List<(TypeSignature Concrete, TypeSignature OpenParam)>();

        void AddInst(int instIdx, GenericParameterType kind, IList<GenericParameter>? parameters)
        {
            if (instIdx < 0 || (uint)instIdx >= (uint)reg.GenericInstVas.Count) return;
            var args = reg.ReadGenericInst(reg.GenericInstVas[instIdx]).TypeArgVas;
            for (var i = 0; i < args.Count; i++)
            {
                var concrete = stubs.ToSig(module, reg.GetTypeAt(args[i]));
                var openParam = new GenericParameterSignature(kind, i);
                if (IsObjectSignature(concrete))
                {
                    if (parameters is not null && i < parameters.Count && IsTyped(parameters[i]))
                        typedObjectSlots.Add(openParam);
                    continue;
                }
                // System.Object[] for a typed slot is the same erasure one array level down: the body builds and passes
                // T[] / T[,] and the shared code was compiled against object[].
                var rank = parameters is not null && i < parameters.Count && IsTyped(parameters[i]) ? IsObjectArray(concrete) : 0;
                if (rank > 0)
                {
                    var param = rank == 1
                        ? (TypeSignature)openParam.MakeSzArrayType()
                        : new ArrayTypeSignature(openParam, rank);
                    erasedArrayRules.Add((concrete, param));
                    continue;
                }
                rules.Add((concrete, openParam));
            }
        }

        // body.Owner is only assigned when the body is attached to the method, which happens after this call.
        var declaring = (method ?? body.Owner)?.DeclaringType;
        AddInst(spec.ClassInstIndex, GenericParameterType.Type, declaring?.GenericParameters);
        AddInst(spec.MethodInstIndex, GenericParameterType.Method, (method ?? body.Owner)?.GenericParameters);
        rules.AddRange(erasedArrayRules);
        if (rules.Count == 0 && typedObjectSlots.Count == 0) return;

        // Only allow bare concrete-type replacement when each concrete type maps uniquely to one generic parameter.
        var uniqueRules = rules
            .GroupBy(r => r.Concrete, SignatureComparer.Default)
            .Where(g => g.Count() == 1)
            .Select(g => g.First())
            .ToList();
        if (uniqueRules.Count == 0 && typedObjectSlots.Count == 0) return;

        RewriteBody(body, uniqueRules, typedObjectSlots);
    }

    /// <summary>
    /// A shared generic body usually has a code pointer of its own, so it is lifted without a donor
    /// (<see cref="Apply"/> never runs) even though IL2CPP compiled it once against <c>object</c> for every slot the
    /// source typed: <c>T[]</c> and <c>Foo&lt;T&gt;</c> arrive as <c>object[]</c> / <c>Foo&lt;object&gt;</c>.
    /// A type-argument-position <c>object</c> is then the erased form of the single typed method parameter, which is
    /// the only reading that makes the state-machine/builder signatures agree. With more than one typed parameter the
    /// slot is ambiguous, so the body is left alone rather than guessed.
    /// </summary>
    public static void ApplyShared(CilMethodBody body, IList<GenericParameter>? parameters)
    {
        if (parameters is null || parameters.Count == 0) return;

        var typedObjectSlots = new List<GenericParameterSignature>();
        for (var i = 0; i < parameters.Count; i++)
            if (IsTyped(parameters[i]))
                typedObjectSlots.Add(new GenericParameterSignature(GenericParameterType.Method, i));
        if (typedObjectSlots.Count != 1) return;

        RewriteBody(body, [], typedObjectSlots);
    }

    private static void RewriteBody(
        CilMethodBody body,
        List<(TypeSignature Concrete, TypeSignature OpenParam)> uniqueRules,
        List<GenericParameterSignature> typedObjectSlots)
    {
        // Only bare concrete-type rules apply everywhere; an erased slot is only ever a type argument (a bare object
        // local or parameter is a real object).
        TypeSignature RewriteType(TypeSignature sig) => RewriteTypeCore(sig, inArgument: false);

        TypeSignature RewriteTypeCore(TypeSignature sig, bool inArgument)
        {
            if (inArgument && IsObjectSignature(sig) && typedObjectSlots.Count > 0)
                return typedObjectSlots[0];
            foreach (var (concrete, openParam) in uniqueRules)
                if (SignatureComparer.Default.Equals(sig, concrete))
                    return openParam;

            return sig switch
            {
                GenericInstanceTypeSignature gi => new GenericInstanceTypeSignature(
                    gi.GenericType, gi.IsValueType, gi.TypeArguments.Select(a => RewriteTypeCore(a, inArgument: true)).ToArray()),
                SzArrayTypeSignature sz => RewriteTypeCore(sz.BaseType, inArgument).MakeSzArrayType(),
                PointerTypeSignature ptr => RewriteType(ptr.BaseType).MakePointerType(),
                ByReferenceTypeSignature br => RewriteType(br.BaseType).MakeByReferenceType(),
                ArrayTypeSignature arr => new ArrayTypeSignature(RewriteTypeCore(arr.BaseType, inArgument), arr.Rank),
                PinnedTypeSignature pin => RewriteType(pin.BaseType).MakePinnedType(),
                _ => sig,
            };
        }

        ITypeDefOrRef RewriteTypeDefOrRef(ITypeDefOrRef tdr) =>
            tdr is TypeSpecification { Signature: { } ts }
                ? new TypeSpecification(RewriteType(ts))
                : Expr.TypeToken(RewriteType(tdr.ToTypeSignature(false)));

        IMemberRefParent RewriteParent(IMemberRefParent? parent) => parent switch
        {
            TypeSpecification { Signature: { } ps } => new TypeSpecification(RewriteType(ps)),
            ITypeDefOrRef tdr => RewriteTypeDefOrRef(tdr),
            _ => parent!,
        };

        MethodSignature RewriteMethodSig(MethodSignature ms) => new(
            ms.Attributes, RewriteType(ms.ReturnType), ms.ParameterTypes.Select(RewriteType))
        { GenericParameterCount = ms.GenericParameterCount };

        IMethodDescriptor RewriteMethod(IMethodDescriptor md) => md switch
        {
            MethodSpecification mspec => new MethodSpecification(
                (IMethodDefOrRef)RewriteMethod(mspec.Method!),
                new GenericInstanceMethodSignature(mspec.Signature!.TypeArguments.Select(RewriteType))),
            MemberReference { Signature: MethodSignature mSig } mr =>
                new MemberReference(RewriteParent(mr.Parent), mr.Name, RewriteMethodSig(mSig)),
            _ => md,
        };

        IFieldDescriptor RewriteField(IFieldDescriptor fd) => fd switch
        {
            MemberReference { Signature: FieldSignature fSig } mr =>
                new MemberReference(RewriteParent(mr.Parent), mr.Name, new FieldSignature(RewriteType(fSig.FieldType))),
            _ => fd,
        };

        foreach (var lv in body.LocalVariables)
            lv.VariableType = RewriteType(lv.VariableType);

        foreach (var ins in body.Instructions)
        {
            switch (ins.Operand)
            {
                case ITypeDefOrRef tdr:
                    ins.Operand = RewriteTypeDefOrRef(tdr);
                    break;
                // A MemberReference is both an IFieldDescriptor and an IMethodDescriptor, so the signature decides.
                case MemberReference mr:
                    ins.Operand = mr.Signature is FieldSignature ? RewriteField(mr) : RewriteMethod(mr);
                    break;
                case IFieldDescriptor fd:
                    ins.Operand = RewriteField(fd);
                    break;
                case IMethodDescriptor md:
                    ins.Operand = RewriteMethod(md);
                    break;
            }
        }
    }

    /// <summary>The rank of an object array signature, or 0 when the signature is not one.</summary>
    private static int IsObjectArray(TypeSignature sig) => sig switch
    {
        SzArrayTypeSignature sz when IsObjectSignature(sz.BaseType) => 1,
        ArrayTypeSignature arr when IsObjectSignature(arr.BaseType) => arr.Rank,
        _ => 0,
    };

    /// <summary>
    /// Metadata types the erasure as a <c>TypeRef System.Object</c> (class Object) or as <c>ELEMENT_TYPE_OBJECT</c>;
    /// stub-built signatures use both, and only the name identifies the shared slot.
    /// </summary>
    private static bool IsObjectSignature(TypeSignature sig) => sig.FullName == "System.Object";

    /// <summary>True for a generic parameter that constrains the erased slot to something other than object.</summary>
    private static bool IsTyped(GenericParameter parameter) =>
        (parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0
        || parameter.Constraints.Any(c => c.Constraint is { } t && !IsSystemObject(t));

    private static bool IsSystemObject(ITypeDefOrRef t) => t switch
    {
        TypeReference tr => tr.Name == "Object" && tr.Namespace == "System",
        TypeDefinition td => td.Name == "Object" && td.Namespace == "System",
        _ => false,
    };
}
