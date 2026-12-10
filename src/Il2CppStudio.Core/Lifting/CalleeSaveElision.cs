using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Recognises the x64 prologue/epilogue that saves and restores a callee-saved register
/// (<c>mov [frame+8], rbx</c> … <c>mov rbx, [rsp+70h]</c>). Split out of <see cref="BlockLifter"/> so the shape rules are
/// testable without a native function to lift; the caller supplies the frame-relative slot key.
/// </summary>
internal static class CalleeSaveElision
{
    /// <summary>Registers the SysV x64 ABI requires a function to preserve.</summary>
    internal static readonly Register[] Registers =
    [
        Register.RBX, Register.RBP, Register.RSI, Register.RDI,
        Register.R12, Register.R13, Register.R14, Register.R15,
    ];

    /// <summary>
    /// First entry-frame slot that holds a saved register: the shadow space above the return address. Incoming stack
    /// arguments start at <c>0x28</c>, and ordinary locals live below the entry RSP (negative keys).
    /// </summary>
    internal const long FirstHomeSlot = 0x8;

    /// <summary>One past the last entry-frame slot that holds a saved register.</summary>
    internal const long EndOfHomeSlots = 0x28;

    /// <summary>True for a slot key inside the entry frame's saved-register area.</summary>
    internal static bool IsSaveSlot(long key) => key >= FirstHomeSlot && key < EndOfHomeSlots;

    /// <summary>
    /// Matches the instruction shape of a save or restore: a 64-bit <c>mov</c> between a callee-saved register and a
    /// simple memory operand (no index, no rip-relative base). <paramref name="isStore"/> distinguishes the prologue
    /// save from the epilogue restore; the frame-relative key is the caller's job because only it can resolve a frame
    /// copy register.
    /// </summary>
    internal static bool TryMatch(in Instruction ins, out Register reg, out bool isStore)
    {
        reg = Register.None;
        isStore = false;
        if (ins.Mnemonic != Mnemonic.Mov || ins.MemoryIndex != Register.None) return false;
        isStore = ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register;
        var isLoad = ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory;
        if (!isStore && !isLoad) return false;
        if (ins.MemoryBase == Register.None || ins.MemoryBase == Register.RIP) return false;
        reg = BlockGraph.Normalize(isStore ? ins.Op1Register : ins.Op0Register);
        return Registers.Contains(reg) && ins.MemorySize.GetSize() == 8;
    }
}
