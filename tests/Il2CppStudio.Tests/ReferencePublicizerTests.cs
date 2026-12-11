using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Reference-copy publicizing rules: duplicated type full names stay public only in their home
/// assembly's copy (non-home copies are demoted, not merely skipped), and Unsafe.As carries the
/// allows-ref-struct anti-constraint the original BCL compilation predates.
/// </summary>
public sealed class ReferencePublicizerTests
{
    private static byte[] BuildModule(string assemblyName, Action<ModuleDefinition> populate)
    {
        var module = new ModuleDefinition(assemblyName + ".dll");
        var assembly = new AssemblyDefinition(assemblyName, new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        populate(module);
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }

    private static TypeDefinition AddType(ModuleDefinition module, string ns, string name,
        TypeAttributes attrs, TypeSignature? baseType = null)
    {
        var td = new TypeDefinition(ns, name, attrs) { BaseType = (baseType ?? module.CorLibTypeFactory.Object).ToTypeDefOrRef() };
        module.TopLevelTypes.Add(td);
        return td;
    }

    [Fact]
    public void DemotesDuplicatedTypeInNonHomeCopyOnly()
    {
        var bytes = BuildModule("ZString", module =>
        {
            // Already public in the source stub (like Mono.Security's RSAManaged): demotion, not just
            // skipping the publicize step, is what removes the ambiguity.
            AddType(module, "System", "Number", TypeAttributes.Public | TypeAttributes.Sealed);
            AddType(module, "System", "OtherInternal", TypeAttributes.NotPublic | TypeAttributes.Sealed);
        });

        var published = ModuleDefinition.FromBytes(ReferencePublicizer.Publicize(bytes, new HashSet<string> { "System.Number" }));

        var number = published.TopLevelTypes.Single(t => t.Name?.Value == "Number");
        Assert.NotEqual(TypeAttributes.Public, number.Attributes & TypeAttributes.VisibilityMask);
        var other = published.TopLevelTypes.Single(t => t.Name?.Value == "OtherInternal");
        Assert.Equal(TypeAttributes.Public, other.Attributes & TypeAttributes.VisibilityMask);
    }

    [Fact]
    public void UnsafeAsGetsAllowByRefLikeAntiConstraint()
    {
        var bytes = BuildModule("mscorlib", module =>
        {
            var f = module.CorLibTypeFactory;
            var unsafeType = AddType(module, "System.Runtime.CompilerServices", "Unsafe",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            var tFrom = new GenericParameter("TFrom");
            var tTo = new GenericParameter("TTo");
            var sig = MethodSignature.CreateStatic(f.Void, 2,
                new[] { new ByReferenceTypeSignature(new GenericParameterSignature(GenericParameterType.Method, 0)) });
            var asMethod = new MethodDefinition("As", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, sig);
            asMethod.GenericParameters.Add(tFrom);
            asMethod.GenericParameters.Add(tTo);
            unsafeType.Methods.Add(asMethod);
        });

        var published = ModuleDefinition.FromBytes(ReferencePublicizer.Publicize(bytes));

        var unsafeType = published.GetAllTypes().Single(t => t.Name?.Value == "Unsafe");
        var asMethod = unsafeType.Methods.Single(m => m.Name?.Value == "As");
        Assert.All(asMethod.GenericParameters, gp => Assert.True(gp.HasAllowByRefLike));
    }
}
