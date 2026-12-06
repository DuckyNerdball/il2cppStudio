using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

[Collection(TemplateBuildCollection.Name)]
public sealed class IcfDisambiguationTests(TemplateBuildFixture fx)
{
    [Fact]
    public void Choose_UsesCallerAffinity_ReturnUsage_And_CrossCallerConsensus_WhenReceiverAmbiguous()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        // Pick two unrelated methods from different assemblies / namespaces and different return kinds:
        // (1) UnityEngine.Application::Quit (void) or a non-Assembly-CSharp method
        // (2) Assembly-CSharp GameControllerScript method (or float-returning method)
        var acsType = ws.Model.Types.First(t => t.ImageName == "Assembly-CSharp.dll" && t.Methods.Count > 0 && t.Methods.Any(m => !m.IsStatic && m.ParameterNames.Count == 0));
        var acsMethod = acsType.Methods.First(m => m.ParameterNames.Count == 0);

        var otherType = ws.Model.Types.First(t =>
            t.ImageName != "Assembly-CSharp.dll"
            && (md.TypeDefinitions[t.Index].Flags & 0x7) is 1 or 2
            && !t.Raw.IsValueType
            && t.Methods.Any(m => m.ParameterNames.Count == 0 && !m.Name.Contains('.')));
        var otherMethod = otherType.Methods.First(m => m.ParameterNames.Count == 0 && !m.Name.Contains('.'));

        var fakeVa = 0x140001000UL;
        var cOther = new NativeSymbol(fakeVa, otherMethod.Index, -1, $"{otherType.FullName}::{otherMethod.Name}", null);
        var cAcs = new NativeSymbol(fakeVa, acsMethod.Index, -1, $"{acsType.FullName}::{acsMethod.Name}", null);

        // 1. Caller assembly affinity prefers candidate from caller's assembly when receiverTypeDef == -1.
        var chosenAffinity = IcfResolver.Choose(
            [cOther, cAcs],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(CallerTypeDef: acsType.Index, CallerMethodIndex: acsMethod.Index));
        Assert.Equal(acsMethod.Index, chosenAffinity.MethodIndex);

        // 2. Return value usage: void vs float returner from same assembly
        var voidMethod = FindMethodWithReturn(ws, Il2CppTypeEnum.Void);
        var floatMethod = FindMethodWithReturn(ws, Il2CppTypeEnum.R4);
        Assert.NotNull(voidMethod);
        Assert.NotNull(floatMethod);

        var cVoid = new NativeSymbol(fakeVa, voidMethod!.Value.Method.Index, -1, $"{voidMethod.Value.Type.FullName}::{voidMethod.Value.Method.Name}", null);
        var cFloat = new NativeSymbol(fakeVa, floatMethod!.Value.Method.Index, -1, $"{floatMethod.Value.Type.FullName}::{floatMethod.Value.Method.Name}", null);

        var chosenFloat = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(ReturnValueUsed: true, ExpectedReturnKind: ValueKind.R4));
        Assert.Equal(floatMethod.Value.Method.Index, chosenFloat.MethodIndex);

        // 3. Cross-caller consensus profile (multiple callers reading XMM0) selects float returner even with single-site hint omitted
        var profile = new IcfCrossCallerProfile();
        var stats = profile.GetOrAdd(fakeVa);
        stats.SiteCount = 5;
        stats.ReturnFloatUsedCount = 4;

        var chosenByProfile = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(CrossCallerProfile: profile));
        Assert.Equal(floatMethod.Value.Method.Index, chosenByProfile.MethodIndex);

        // 4. Direct receiver match (depth == 0) still dominates over cross-caller profile
        var chosenDirect = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: voidMethod.Value.Type.Index,
            md, reg, names,
            context: new IcfCallContext(CrossCallerProfile: profile));
        Assert.Equal(voidMethod.Value.Method.Index, chosenDirect.MethodIndex);
    }

    private static (TypeModel Type, MethodModel Method)? FindMethodWithReturn(Il2CppStudio.Core.Workspace.Il2CppWorkspace ws, Il2CppTypeEnum retEnum)
    {
        foreach (var t in ws.Model.Types)
        {
            if (t.ImageName != "Assembly-CSharp.dll" || t.Raw.IsValueType) continue;
            foreach (var m in t.Methods)
            {
                if (m.Name.Contains('.') || m.Name.Contains('<')) continue;
                if (ws.Registration!.TryGetType(m.ReturnTypeIndex, out var rt) && rt.Type == retEnum && !rt.ByRef)
                    return (t, m);
            }
        }
        return null;
    }
}
