using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Address of a stack slot whose type is not known yet (resolved when it reaches a typed call argument).</summary>
public sealed class StackAddrPlaceholder(long key) : Expr
{
    public long Key => key;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        Diagnostics.ShapeCounters.Hit("stackaddr-emit-total");
        ctx.Native($"&stack[0x{key:X}]");
        ctx.IL.Add(CilOpCodes.Conv_I);
    }
    public override string Describe() => $"&stack[0x{key:X}]";
}

/// <summary>
/// Address of a stack slot already bound to a typed local: the
/// local's address plus the exact byte offset into it. Unlike the
/// placeholder, this is a proven value — a consumer demanding the
/// address as an integer (a field store, a conditional select, a
/// native-call argument) gets <c>ldloca</c> instead of native
/// residue. Only a slot the lifter itself bound may produce one;
/// an unbound slot stays a placeholder and declines.
/// </summary>
public sealed class BoundStackAddressExpr(CilLocalVariable local, long offset) : Expr
{
    public CilLocalVariable Local => local;
    public long Offset => offset;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        ctx.IL.Add(CilOpCodes.Ldloca, local);
        if (offset != 0)
        {
            ctx.IL.Add(CilOpCodes.Ldc_I8, offset);
            ctx.IL.Add(CilOpCodes.Add);
        }
        ctx.IL.Add(CilOpCodes.Conv_I);
    }
    public override string Describe() =>
        offset == 0 ? "&local" : $"&local+0x{offset:X}";
}
