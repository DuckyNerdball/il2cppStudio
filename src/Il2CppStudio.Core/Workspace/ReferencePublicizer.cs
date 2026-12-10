using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Writes a compile-only copy of a stub assembly with every type and member public (a "publicized" reference, as used
/// by the Unity modding community). IL2CPP inlines small methods, so lifted code legitimately reads private fields of
/// other classes (<c>Button.m_OnClick</c>); against a publicized reference that code binds. Only the reference copy
/// in <c>_references</c> is changed - the decompiled declarations keep their real accessibility.
/// </summary>
public static class ReferencePublicizer
{
    public static byte[] Publicize(byte[] image)
    {
        var module = ModuleDefinition.FromBytes(image);
        // A reference assembly is only ever read for signatures, so its method bodies can go. They have to go before
        // the helper type below: a lifted body calls that type, and a body whose declaring type was removed from the
        // module cannot be serialized (AsmResolver: "Member … was not imported into the module").
        foreach (var type in module.GetAllTypes())
        {
            foreach (var m in type.Methods)
            {
                if (m.CilMethodBody is null) continue;
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldnull);
                body.Instructions.Add(CilOpCodes.Throw);
                m.CilMethodBody = body;
            }
        }
        // Every stub carries the helper type for its own lifted code; in a referenced assembly it only collides
        // with the exported project's own definition (CS0436/CS0433), so reference copies drop it.
        foreach (var helper in module.TopLevelTypes
                     .Where(t => t.Namespace == "Il2CppStudio.Native" && t.Name == "NativeIntrinsics").ToList())
            module.TopLevelTypes.Remove(helper);
        foreach (var type in module.GetAllTypes())
        {
            if (type.IsModuleType) continue;
            type.Attributes = (type.Attributes & ~TypeAttributes.VisibilityMask) |
                              (type.DeclaringType is null ? TypeAttributes.Public : TypeAttributes.NestedPublic);
            foreach (var f in type.Fields)
                f.Attributes = (f.Attributes & ~(FieldAttributes.FieldAccessMask | FieldAttributes.InitOnly)) | FieldAttributes.Public;
            foreach (var m in type.Methods)
            {
                // protected / protected internal stay as they are: overrides in the compiled project must match them.
                var access = m.Attributes & MethodAttributes.MemberAccessMask;
                if (access is MethodAttributes.Family or MethodAttributes.FamilyOrAssembly && m.IsVirtual
                    && m.Name != "GetTextContainerLocalCorners") continue;
                m.Attributes = (m.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Public;
            }
        }
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }
}
