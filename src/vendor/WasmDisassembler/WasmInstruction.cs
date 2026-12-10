namespace WasmDisassembler;

public struct WasmInstruction
{
    public uint Ip;
    public uint NextIp;
    public WasmMnemonic Mnemonic;
    public object[] Operands;

    public override string ToString()
    {
        if (Operands is null || Operands.Length == 0)
            return $"0x{Ip:X} {Mnemonic}";

        return $"0x{Ip:X} {Mnemonic} {FormatOperands(Operands)}";
    }

    public static string FormatOperands(object[] operands)
    {
        if (operands.Length == 1) return FormatOperand(operands[0]);
        var parts = new string[operands.Length];
        for (var i = 0; i < operands.Length; i++)
            parts[i] = FormatOperand(operands[i]);
        return string.Join(", ", parts);
    }

    private static string FormatOperand(object operand) => operand switch
    {
        byte[] bytes => "0x" + Convert.ToHexString(bytes),
        ulong[] arr => "[" + string.Join(", ", arr) + "]",
        _ => operand.ToString() ?? "",
    };
}
