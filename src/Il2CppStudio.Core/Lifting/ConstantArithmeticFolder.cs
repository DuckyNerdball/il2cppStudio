using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Folds two adjacent integer constants consumed by an arithmetic instruction (<c>ldc.i4 0; ldc.i4.s 70; add</c>).
/// Lifted code routinely rebuilds compile-time constants from the native instruction sequence, and the unreduced form
/// costs more than tidiness: ILSpy only rewrites <c>RuntimeHelpers.InitializeArray</c> into a real array initializer
/// when the array length is a literal, so <c>new byte[0 + 70]</c> keeps the raw <c>ldtoken</c> and emits
/// <c>/*OpCode not supported: LdMemberToken*/</c> instead of the data.
/// </summary>
public static class ConstantArithmeticFolder
{
    /// <summary>Folds in place, leaving <c>nop</c>s so branch targets inside the sequence stay anchored.</summary>
    public static int Apply(CilMethodBody body)
    {
        var instructions = body.Instructions;
        var folded = 0;
        for (var i = 0; i + 2 < instructions.Count; i++)
        {
            var first = instructions[i];
            var second = instructions[i + 1];
            var binop = instructions[i + 2];
            if (!TryConstant(first, out var a, out var wide)) continue;
            if (!TryConstant(second, out var b, out var wideRight) || wideRight != wide) continue;
            if (!TryFold(binop.OpCode.Code, a, b, wide, out var value)) continue;

            first.Operand = null;
            first.OpCode = CilOpCodes.Nop;
            second.Operand = null;
            second.OpCode = CilOpCodes.Nop;
            if (wide)
            {
                binop.OpCode = CilOpCodes.Ldc_I8;
                binop.Operand = value;
            }
            else
            {
                binop.OpCode = CilOpCodes.Ldc_I4;
                binop.Operand = unchecked((int)value);
            }
            folded++;
        }
        return folded;
    }

    private static bool TryConstant(CilInstruction ins, out long value, out bool wide)
    {
        wide = false;
        value = 0;
        switch (ins.OpCode.Code)
        {
            case CilCode.Ldc_I4_M1: value = -1; return true;
            case CilCode.Ldc_I4_0: value = 0; return true;
            case CilCode.Ldc_I4_1: value = 1; return true;
            case CilCode.Ldc_I4_2: value = 2; return true;
            case CilCode.Ldc_I4_3: value = 3; return true;
            case CilCode.Ldc_I4_4: value = 4; return true;
            case CilCode.Ldc_I4_5: value = 5; return true;
            case CilCode.Ldc_I4_6: value = 6; return true;
            case CilCode.Ldc_I4_7: value = 7; return true;
            case CilCode.Ldc_I4_8: value = 8; return true;
            case CilCode.Ldc_I4_S: value = ins.Operand is sbyte sb ? sb : Convert.ToInt64(ins.Operand); return true;
            case CilCode.Ldc_I4: value = ins.Operand is int i32 ? i32 : Convert.ToInt64(ins.Operand); return true;
            case CilCode.Ldc_I8:
                wide = true;
                value = ins.Operand is long i64 ? i64 : Convert.ToInt64(ins.Operand);
                return true;
            default:
                return false;
        }
    }

    private static bool TryFold(CilCode op, long a, long b, bool wide, out long value)
    {
        value = 0;
        if (wide)
        {
            switch (op)
            {
                case CilCode.Add: value = unchecked(a + b); return true;
                case CilCode.Sub: value = unchecked(a - b); return true;
                case CilCode.Mul: value = unchecked(a * b); return true;
                case CilCode.And: value = a & b; return true;
                case CilCode.Or: value = a | b; return true;
                case CilCode.Xor: value = a ^ b; return true;
                case CilCode.Shl: value = a << (int)(b & 63); return true;
                case CilCode.Shr: value = a >> (int)(b & 63); return true;
                case CilCode.Shr_Un: value = unchecked((long)((ulong)a >> (int)(b & 63))); return true;
                default: return false;
            }
        }

        var x = unchecked((int)a);
        var y = unchecked((int)b);
        int result;
        switch (op)
        {
            case CilCode.Add: result = unchecked(x + y); break;
            case CilCode.Sub: result = unchecked(x - y); break;
            case CilCode.Mul: result = unchecked(x * y); break;
            case CilCode.And: result = x & y; break;
            case CilCode.Or: result = x | y; break;
            case CilCode.Xor: result = x ^ y; break;
            case CilCode.Shl: result = x << (y & 31); break;
            case CilCode.Shr: result = x >> (y & 31); break;
            case CilCode.Shr_Un: result = unchecked((int)((uint)x >> (y & 31))); break;
            default: return false;
        }
        value = result;
        return true;
    }
}
