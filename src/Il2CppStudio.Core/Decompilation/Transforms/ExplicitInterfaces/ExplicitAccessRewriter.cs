using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Rewrites an access through a dotted metadata name into a cast to the interface.</summary>
internal static class ExplicitAccessRewriter
{
    public static void Apply(List<(MemberReferenceExpression Access, string Interface, string Name)> accesses)
    {
        foreach (var (access, rawIface, name) in accesses)
        {
            if (access.Parent is null) continue;
            var iface = ExplicitMemberNames.StripExternAlias(rawIface);
            var target = access.Target is ThisReferenceExpression or BaseReferenceExpression ? new ThisReferenceExpression() : access.Target.Detach();
            if (ExplicitMemberNames.ContainsOpenTypeParam(iface))
            {
                while (target is CastExpression or ParenthesizedExpression)
                    target = target is CastExpression c ? c.Expression.Detach() : ((ParenthesizedExpression)target).Expression.Detach();
                access.Target = target;
                access.MemberName = name;
                continue;
            }
            access.Target = new ParenthesizedExpression(new CastExpression(new SimpleType(ExplicitMemberNames.Qualified(iface)), target));
            access.MemberName = name;
        }
    }
}
