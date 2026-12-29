using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private Expr BuildFlagCompare(Arm64ConditionalKind c) =>
        _flagKind is FlagKind.ConditionalCompare or FlagKind.ConditionalAdd
                or FlagKind.ConditionalFloatCompare
            ? ConditionalFlagCondition(_flagPrior, _flagKind, _flagLeft, _flagRight, _flagNzcv, c)
            : Arm64Condition(_flagKind, _flagLeft, _flagRight, c);

    /// <summary>
    /// Exact condition after a conditional compare: when the prior
    /// condition held, the flags are the new compare's; when it did
    /// not, the flags are the NZCV immediate. So a consumer
    /// condition the immediate satisfies is <c>!prior || new</c>,
    /// and one it does not is <c>prior &amp;&amp; new</c>. An unknown
    /// prior or a new condition the inner compare does not
    /// determine stays visible residue.
    /// </summary>
    internal static Expr ConditionalFlagCondition(Expr? prior, FlagKind kind,
        Expr? left, Expr? right, int nzcv, Arm64ConditionalKind c)
    {
        if (c == Arm64ConditionalKind.AL) return new ConstExpr(1, ValueKind.I4);
        if (prior is null || prior is NativeExpr || left is null)
        {
            ShapeCounters.Hit($"arm64-cond-residue:kind={kind}:cond={c}");
            return new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
        }
        var innerKind = kind switch
        {
            FlagKind.ConditionalCompare => FlagKind.Compare,
            FlagKind.ConditionalAdd => FlagKind.ResultSignZero,
            _ => FlagKind.FloatCompare,
        };
        // An inner exact descriptor equality is retained as the
        // isinst result: the equality condition holds exactly when
        // the test passes, but descriptor-address ordering is not
        // determined by the type test and stays residue.
        Expr inner;
        if (left is IsInstExpr)
        {
            if (c is not (Arm64ConditionalKind.EQ or Arm64ConditionalKind.NE))
            {
                ShapeCounters.Hit($"arm64-cond-residue:kind={kind}:cond={c}:exact-klass-order");
                return new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
            }
            inner = new CompareExpr(
                c == Arm64ConditionalKind.EQ ? Condition.Ne : Condition.Eq,
                left, new ConstExpr(0, ValueKind.I4));
        }
        else
        {
            inner = Arm64Condition(innerKind, left, right, c);
        }
        if (inner is NativeExpr) return inner;
        if (inner is ConstExpr innerConst)
            return NzcvCondition(nzcv, c) == (innerConst.Value != 0)
                ? innerConst
                : NzcvCondition(nzcv, c) ? BoolNot(prior) : prior;
        return NzcvCondition(nzcv, c)
            ? BoolOr(BoolNot(prior), inner)
            : BoolAnd(prior, inner);
    }

    /// <summary>Whether an NZCV immediate (N=8, Z=4, C=2, V=1)
    /// satisfies a condition code, by the architecture definition.</summary>
    internal static bool NzcvCondition(int nzcv, Arm64ConditionalKind c)
    {
        var n = (nzcv & 8) != 0;
        var z = (nzcv & 4) != 0;
        var carry = (nzcv & 2) != 0;
        var v = (nzcv & 1) != 0;
        return c switch
        {
            Arm64ConditionalKind.EQ => z,
            Arm64ConditionalKind.NE => !z,
            Arm64ConditionalKind.HS => carry,
            Arm64ConditionalKind.LO => !carry,
            Arm64ConditionalKind.MI => n,
            Arm64ConditionalKind.PL => !n,
            Arm64ConditionalKind.VS => v,
            Arm64ConditionalKind.VC => !v,
            Arm64ConditionalKind.HI => carry && !z,
            Arm64ConditionalKind.LS => !carry || z,
            Arm64ConditionalKind.GE => n == v,
            Arm64ConditionalKind.LT => n != v,
            Arm64ConditionalKind.GT => !z && n == v,
            Arm64ConditionalKind.LE => z || n != v,
            _ => true,
        };
    }

    /// <summary>
    /// Carry the flag producer across a block edge. A conditional
    /// branch does not change NZCV, so a successor may reuse the
    /// compare/test/result its predecessors computed — but only when
    /// every predecessor was already emitted, all of them agree on
    /// the producer kind and operands, and the operands are stable
    /// reads (locals, arguments, constants, fields, and pure
    /// combinations of them) whose re-emission at the use site reads
    /// the same value. A disagreeing join, an unemitted predecessor,
    /// or a native/marker/call operand declines to unknown flags,
    /// which stay visible residue rather than a guessed condition.
    /// </summary>
    private void RestoreEntryFlags(Arm64Block block)
    {
        var preds = block.Predecessors;
        if (preds.Count == 0 || !preds.All(_exitFlags.ContainsKey)) return;
        var first = _exitFlags[preds[0]];
        if (first.Kind == FlagKind.Unknown || first.Left is null) return;
        if (!IsStableFlagOperand(first.Left)
            || first.Right is not null && !IsStableFlagOperand(first.Right)
            || first.Prior is not null && !IsStableFlagOperand(first.Prior))
            return;
        foreach (var pred in preds.Skip(1))
        {
            var other = _exitFlags[pred];
            if (other.Kind != first.Kind
                || !SameFlagOperand(first.Left, other.Left)
                || !SameFlagOperand(first.Right, other.Right)
                || !SameFlagOperand(first.Prior, other.Prior)
                || other.Nzcv != first.Nzcv)
                return;
        }
        _flagKind = first.Kind;
        _flagLeft = first.Left;
        _flagRight = first.Right;
        _flagPrior = first.Prior;
        _flagNzcv = first.Nzcv;
        Counter($"arm64-flag-carry:{first.Kind}:preds{Math.Min(preds.Count, 8)}");
    }

    private static bool IsStableFlagOperand(Expr expr) => expr switch
    {
        ConstExpr or FloatExpr or StringExpr or LocalExpr or ArgExpr
            or StaticFieldExpr => true,
        FieldExpr field => IsStableFlagOperand(field.Instance),
        BinaryExpr binary => IsStableFlagOperand(binary.Left) && IsStableFlagOperand(binary.Right),
        CompareExpr compare => IsStableFlagOperand(compare.Left) && IsStableFlagOperand(compare.Right),
        IsInstExpr isInst => IsStableFlagOperand(isInst.Operand),
        UnaryExpr unary => IsStableFlagOperand(unary.Operand),
        ConvExpr conv => IsStableFlagOperand(conv.Operand),
        _ => false,
    };

    private static bool SameFlagOperand(Expr? a, Expr? b) =>
        a is null || b is null ? a is null && b is null
        : ReferenceEquals(a, b) || SameValue(a, b) || (a, b) switch
        {
            (BinaryExpr x, BinaryExpr y) => x.Op.Code == y.Op.Code && x.Kind == y.Kind
                && SameFlagOperand(x.Left, y.Left) && SameFlagOperand(x.Right, y.Right),
            (CompareExpr x, CompareExpr y) => x.Condition == y.Condition
                && SameFlagOperand(x.Left, y.Left) && SameFlagOperand(x.Right, y.Right),
            (IsInstExpr x, IsInstExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type)
                && SameFlagOperand(x.Operand, y.Operand),
            (UnaryExpr x, UnaryExpr y) => x.Op.Code == y.Op.Code
                && SameFlagOperand(x.Operand, y.Operand),
            (ConvExpr x, ConvExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type)
                && SameFlagOperand(x.Operand, y.Operand),
            _ => false,
        };

    /// <summary>
    /// The exact condition a flag source determines, or visible residue for a condition it does not
    /// determine (any condition on unknown flags, or an arithmetic result whose operands are not
    /// retained). Sign and overflow after an integer compare are exact over the wrapped
    /// difference, and carry/overflow after an integer add are exact over its retained operands:
    /// N is the result sign bit, V the signed-overflow sign test, and C the unsigned wrap test.
    /// Never an unconditional branch, a constant, or a substituted comparison: those fabricate
    /// control flow the native code does not have.
    /// </summary>
    internal static Expr Arm64Condition(FlagKind kind, Expr? left, Expr? right, Arm64ConditionalKind c)
    {
        if (c == Arm64ConditionalKind.AL) return new ConstExpr(1, ValueKind.I4);
        if (kind == FlagKind.Unknown || left is null)
        {
            ShapeCounters.Hit($"arm64-cond-residue:kind={kind}:cond={c}");
            return new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
        }
        var r = right ?? ZeroLike(left);
        Expr Residue()
        {
            ShapeCounters.Hit($"arm64-cond-residue:kind={kind}:cond={c}");
            return new NativeExpr($"arm64_cond_{c.ToString().ToLowerInvariant()}", ValueKind.I4);
        }
        switch (kind)
        {
            case FlagKind.Test:
            case FlagKind.ResultLogical:
            {
                // Logical flag-setting clears carry and overflow, so every condition is exact
                // over the tested/result value.
                Expr tested = left;
                if (kind == FlagKind.Test && !(right is ConstExpr { Value: -1 } || SameValue(left, r)))
                    tested = new BinaryExpr(CilOpCodes.And, left, r, left.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                var zero = ZeroLike(tested);
                return c switch
                {
                    Arm64ConditionalKind.EQ => new CompareExpr(Condition.Eq, tested, zero),
                    Arm64ConditionalKind.NE => new CompareExpr(Condition.Ne, tested, zero),
                    Arm64ConditionalKind.MI or Arm64ConditionalKind.LT => new CompareExpr(Condition.Lt, tested, zero),
                    Arm64ConditionalKind.PL or Arm64ConditionalKind.GE => new CompareExpr(Condition.Ge, tested, zero),
                    Arm64ConditionalKind.GT => new CompareExpr(Condition.Gt, tested, zero),
                    Arm64ConditionalKind.LE => new CompareExpr(Condition.Le, tested, zero),
                    Arm64ConditionalKind.VS or Arm64ConditionalKind.HS or Arm64ConditionalKind.HI => new ConstExpr(0, ValueKind.I4),
                    Arm64ConditionalKind.VC or Arm64ConditionalKind.LO or Arm64ConditionalKind.LS => new ConstExpr(1, ValueKind.I4),
                    _ => Residue(),
                };
            }
            case FlagKind.ResultSignZero:
            {
                // Arithmetic result: N and Z are exact over the result. When the
                // result is a retained integer add, C and V are exact over its
                // operands too, so every condition is determined; any other
                // result shape declines the carry/overflow conditions.
                var zero = ZeroLike(left);
                switch (c)
                {
                    case Arm64ConditionalKind.EQ: return new CompareExpr(Condition.Eq, left, zero);
                    case Arm64ConditionalKind.NE: return new CompareExpr(Condition.Ne, left, zero);
                    case Arm64ConditionalKind.MI: return new CompareExpr(Condition.Lt, left, zero);
                    case Arm64ConditionalKind.PL: return new CompareExpr(Condition.Ge, left, zero);
                }
                if (left is not BinaryExpr { Op.Code: CilCode.Add } sum
                    || !IsIntegerKind(sum.Kind) || !IsIntegerKind(sum.Left.Kind)
                    || !IsIntegerKind(sum.Right.Kind))
                    return Residue();
                var n = new CompareExpr(Condition.Lt, left, zero);
                var v = OverflowOfAdd(sum.Left, sum.Right, left, sum.Kind);
                var carry = new CompareExpr(Condition.LtUn, left, sum.Left);
                var notZero = new CompareExpr(Condition.Ne, left, zero);
                var isZero = new CompareExpr(Condition.Eq, left, zero);
                return c switch
                {
                    Arm64ConditionalKind.GE => new CompareExpr(Condition.Eq, n, v),
                    Arm64ConditionalKind.LT => new CompareExpr(Condition.Ne, n, v),
                    Arm64ConditionalKind.GT => BoolAnd(notZero, new CompareExpr(Condition.Eq, n, v)),
                    Arm64ConditionalKind.LE => BoolOr(isZero, new CompareExpr(Condition.Ne, n, v)),
                    Arm64ConditionalKind.HS => carry,
                    Arm64ConditionalKind.LO => BoolNot(carry),
                    Arm64ConditionalKind.HI => BoolAnd(carry, notZero),
                    Arm64ConditionalKind.LS => BoolOr(BoolNot(carry), isZero),
                    Arm64ConditionalKind.VS => v,
                    Arm64ConditionalKind.VC => BoolNot(v),
                    _ => Residue(),
                };
            }
            case FlagKind.FloatCompare:
                // fcmp sets NZCV to 0110 (equal), 1000 (less), 0010 (greater) or 0011
                // (unordered); each condition below is the exact truth set over those outcomes.
                return c switch
                {
                    Arm64ConditionalKind.EQ => new CompareExpr(Condition.Eq, left, r),
                    Arm64ConditionalKind.NE => new CompareExpr(Condition.Ne, left, r),
                    Arm64ConditionalKind.GT => new CompareExpr(Condition.Gt, left, r),
                    Arm64ConditionalKind.HI => new CompareExpr(Condition.GtUn, left, r),
                    Arm64ConditionalKind.GE => new CompareExpr(Condition.Ge, left, r),
                    Arm64ConditionalKind.HS or Arm64ConditionalKind.PL => new CompareExpr(Condition.GeOrUnordered, left, r),
                    Arm64ConditionalKind.LT => new CompareExpr(Condition.LtUn, left, r),
                    Arm64ConditionalKind.LO or Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, left, r),
                    Arm64ConditionalKind.LE => new CompareExpr(Condition.LeOrUnordered, left, r),
                    Arm64ConditionalKind.LS => new CompareExpr(Condition.Le, left, r),
                    Arm64ConditionalKind.VS => new CompareExpr(Condition.Unordered, left, r),
                    Arm64ConditionalKind.VC => new CompareExpr(Condition.Ordered, left, r),
                    _ => Residue(),
                };
            default: // Compare: order is exact, and so are N and V over the wrapped difference.
                // A value compared with itself subtracts to zero with
                // no overflow, two constants determine every flag
                // exactly at their operand width, and subtracting zero
                // cannot overflow: fold those before the general form.
                if (c is Arm64ConditionalKind.MI or Arm64ConditionalKind.PL
                        or Arm64ConditionalKind.VS or Arm64ConditionalKind.VC)
                {
                    if (SameValue(left, r))
                        return new ConstExpr(c is Arm64ConditionalKind.PL or Arm64ConditionalKind.VC ? 1 : 0,
                            ValueKind.I4);
                    if (left is ConstExpr lc && r is ConstExpr rc)
                    {
                        var width = lc.Kind == ValueKind.I8 || rc.Kind == ValueKind.I8 ? 64 : 32;
                        var constDiff = width == 64
                            ? unchecked(lc.Value - rc.Value)
                            : unchecked((int)lc.Value - (int)rc.Value);
                        var constOverflow = width == 64
                            ? (lc.Value ^ rc.Value) < 0 && (lc.Value ^ constDiff) < 0
                            : ((int)lc.Value ^ (int)rc.Value) < 0 && ((int)lc.Value ^ (int)constDiff) < 0;
                        var set = c switch
                        {
                            Arm64ConditionalKind.MI => constDiff < 0,
                            Arm64ConditionalKind.PL => constDiff >= 0,
                            Arm64ConditionalKind.VS => constOverflow,
                            _ => !constOverflow,
                        };
                        return new ConstExpr(set ? 1 : 0, ValueKind.I4);
                    }
                    if (r is ConstExpr { Value: 0 })
                    {
                        var zero = ZeroLike(left);
                        return c switch
                        {
                            Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, left, zero),
                            Arm64ConditionalKind.PL => new CompareExpr(Condition.Ge, left, zero),
                            Arm64ConditionalKind.VS => new ConstExpr(0, ValueKind.I4),
                            _ => new ConstExpr(1, ValueKind.I4),
                        };
                    }
                }
                switch (c)
                {
                    case Arm64ConditionalKind.EQ: return SimplifyCompare(Condition.Eq, left, r);
                    case Arm64ConditionalKind.NE: return SimplifyCompare(Condition.Ne, left, r);
                    case Arm64ConditionalKind.LT: return new CompareExpr(Condition.Lt, left, r);
                    case Arm64ConditionalKind.LE: return new CompareExpr(Condition.Le, left, r);
                    case Arm64ConditionalKind.GT: return new CompareExpr(Condition.Gt, left, r);
                    case Arm64ConditionalKind.GE: return new CompareExpr(Condition.Ge, left, r);
                    case Arm64ConditionalKind.LO: return new CompareExpr(Condition.LtUn, left, r);
                    case Arm64ConditionalKind.LS: return new CompareExpr(Condition.LeUn, left, r);
                    case Arm64ConditionalKind.HI: return new CompareExpr(Condition.GtUn, left, r);
                    case Arm64ConditionalKind.HS: return new CompareExpr(Condition.GeUn, left, r);
                }
                if (!IsIntegerKind(left.Kind) || !IsIntegerKind(r.Kind))
                    return Residue();
                var diffKind = left.Kind == ValueKind.I8 || r.Kind == ValueKind.I8
                    ? ValueKind.I8 : ValueKind.I4;
                var diff = new BinaryExpr(CilOpCodes.Sub, left, r, diffKind);
                var diffZero = new ConstExpr(0, diffKind);
                return c switch
                {
                    // MI/PL read N alone: the sign bit of the wrapped difference,
                    // which is not the signed order when the subtraction overflows.
                    Arm64ConditionalKind.MI => new CompareExpr(Condition.Lt, diff, diffZero),
                    Arm64ConditionalKind.PL => new CompareExpr(Condition.Ge, diff, diffZero),
                    Arm64ConditionalKind.VS => OverflowOfSub(left, r, diff, diffKind),
                    Arm64ConditionalKind.VC => BoolNot(OverflowOfSub(left, r, diff, diffKind)),
                    _ => Residue(),
                };
        }
    }

    private static bool IsIntegerKind(ValueKind kind) => kind is ValueKind.I4 or ValueKind.I8;

    private static Expr BoolAnd(Expr a, Expr b) =>
        new BinaryExpr(CilOpCodes.And, a, b, ValueKind.I4);

    private static Expr BoolOr(Expr a, Expr b) =>
        new BinaryExpr(CilOpCodes.Or, a, b, ValueKind.I4);

    private static Expr BoolNot(Expr a) =>
        new CompareExpr(Condition.Eq, a, new ConstExpr(0, ValueKind.I4));

    // Signed overflow of a - b: the operands differ in sign and the result
    // sign differs from the minuend sign.
    private static Expr OverflowOfSub(Expr a, Expr b, Expr diff, ValueKind kind) =>
        new CompareExpr(Condition.Lt,
            new BinaryExpr(CilOpCodes.And,
                new BinaryExpr(CilOpCodes.Xor, a, b, kind),
                new BinaryExpr(CilOpCodes.Xor, a, diff, kind), kind),
            new ConstExpr(0, kind));

    // Signed overflow of a + b: the result sign differs from both operand signs.
    private static Expr OverflowOfAdd(Expr a, Expr b, Expr sum, ValueKind kind) =>
        new CompareExpr(Condition.Lt,
            new BinaryExpr(CilOpCodes.And,
                new BinaryExpr(CilOpCodes.Xor, a, sum, kind),
                new BinaryExpr(CilOpCodes.Xor, b, sum, kind), kind),
            new ConstExpr(0, kind));

    /// <summary>
    /// Whether the block reads the incoming NZCV flags before anything
    /// redefines or clobbers them: a conditional branch or select, or a
    /// conditional compare (which also reads the prior condition). A
    /// flag-setting instruction or a call first means the incoming flags
    /// are dead in this block.
    /// </summary>
    internal static bool BlockConsumesInheritedFlags(List<Arm64Insn> insns, Arm64Block block)
    {
        for (var i = block.Start; i < block.End && i < insns.Count; i++)
        {
            var ins = insns[i].Ins;
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.CSET or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC
                    or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG or Arm64Mnemonic.FCSEL
                    or Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG
                    or Arm64Mnemonic.CCMP or Arm64Mnemonic.CCMN or Arm64Mnemonic.FCCMP:
                    return true;
                case Arm64Mnemonic.B when ins.OperandCount == 2:
                    return true;
                case Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST
                    or Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE
                    or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS
                    or Arm64Mnemonic.ANDS or Arm64Mnemonic.BICS or Arm64Mnemonic.NEGS
                    or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.RET:
                    return false;
            }
        }
        return false;
    }

    // A flag operand that may be snapshotted into a join local at a block
    // exit: a pure value over locals, arguments and constants. Field,
    // array and indirect reads decline: re-reading them on a path that
    // never consumes the flags could fault or observe a later mutation,
    // and residue or call forms are not proven values at all.
    private static bool IsSnapshotableFlagOperand(Expr e) => e switch
    {
        ConstExpr or FloatExpr or StringExpr or ArgExpr or LocalExpr or MarkerExpr => true,
        BinaryExpr b => IsSnapshotableFlagOperand(b.Left) && IsSnapshotableFlagOperand(b.Right),
        UnaryExpr u => IsSnapshotableFlagOperand(u.Operand),
        ConvExpr cv => IsSnapshotableFlagOperand(cv.Operand),
        CompareExpr cmp => IsSnapshotableFlagOperand(cmp.Left) && IsSnapshotableFlagOperand(cmp.Right),
        CondSelectExpr cs => IsSnapshotableFlagOperand(cs.Cond)
            && IsSnapshotableFlagOperand(cs.TrueVal) && IsSnapshotableFlagOperand(cs.FalseVal),
        MathCallExpr mc => mc.Args.All(IsSnapshotableFlagOperand),
        AddressExpr ae => ae.Target is LocalExpr or ArgExpr,
        StructChunkExpr sc => sc.Source is LocalExpr or ArgExpr,
        IsInstExpr ii => IsSnapshotableFlagOperand(ii.Operand),
        BitCastExpr bc => IsSnapshotableFlagOperand(bc.Operand),
        _ => false,
    };

    private TypeSignature FlagSnapshotType(Expr e) => e.Kind switch
    {
        ValueKind.I4 => _f.Int32,
        ValueKind.I8 => _f.Int64,
        ValueKind.R4 => _f.Single,
        ValueKind.R8 => _f.Double,
        ValueKind.Ref => e.Type ?? _f.Object,
        ValueKind.Native => _f.IntPtr,
        _ => _f.Int64,
    };

    /// <summary>
    /// Record the flags live at a block exit. When a not-yet-entered
    /// successor consumes the incoming flags before redefining them, the
    /// operands are snapshotted into join locals shared by every
    /// predecessor of that successor, so the successor reads the exact
    /// flag source whichever predecessor ran and whatever the successor
    /// stores before consuming. Without such a successor the raw source
    /// is recorded and inheritance still requires every predecessor to
    /// agree on it exactly.
    /// </summary>
    private void RecordExitFlags(EmitContext ctx, Arm64Block block)
    {
        if (_flagKind == FlagKind.Unknown || _flagLeft is null)
        {
            _exitFlags[block] = (FlagKind.Unknown, null, null, null, 0);
            return;
        }
        var consuming = _curInsns is { } insns
            ? block.Successors.Where(s => !_enteredBlocks.Contains(s)
                && BlockConsumesInheritedFlags(insns, s)).ToList()
            : [];
        if (consuming.Count == 0)
        {
            _exitFlags[block] = (_flagKind, _flagLeft, _flagRight, _flagPrior, _flagNzcv);
            return;
        }
        if (!IsSnapshotableFlagOperand(_flagLeft)
            || _flagLeft.Kind is ValueKind.Struct
            || (_flagRight is not null && (!IsSnapshotableFlagOperand(_flagRight)
                || _flagRight.Kind is ValueKind.Struct))
            || (_flagPrior is not null && !IsSnapshotableFlagOperand(_flagPrior)))
        {
            ShapeCounters.Hit($"arm64-flag-inherit:decline:operand-form:kind={_flagKind}");
            _exitFlags[block] = (FlagKind.Unknown, null, null, null, 0);
            return;
        }
        // A join local created by another predecessor must hold this
        // operand at its exact width: a narrower local would truncate a
        // wider compare operand and change the condition on this path.
        var kindMismatch = consuming.Any(succ =>
            (_flagJoinLocals.TryGetValue((succ, 0), out var ll)
                && Expr.KindOf(ll.VariableType) != _flagLeft.Kind)
            || (_flagRight is not null
                && _flagJoinLocals.TryGetValue((succ, 1), out var rl)
                && Expr.KindOf(rl.VariableType) != _flagRight.Kind));
        if (kindMismatch)
        {
            ShapeCounters.Hit($"arm64-flag-inherit:decline:operand-kind:kind={_flagKind}");
            _exitFlags[block] = (FlagKind.Unknown, null, null, null, 0);
            return;
        }
        Expr? snapLeft = null, snapRight = null, snapPrior = null;
        foreach (var succ in consuming)
        {
            var leftLocal = _flagJoinLocals.TryGetValue((succ, 0), out var existingLeft)
                ? existingLeft
                : _flagJoinLocals[(succ, 0)] = NewLocal(FlagSnapshotType(_flagLeft));
            Expr.EmitAs(ctx, _flagLeft, leftLocal.VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, leftLocal);
            snapLeft ??= new LocalExpr(leftLocal);
            if (_flagRight is not null)
            {
                var rightLocal = _flagJoinLocals.TryGetValue((succ, 1), out var existingRight)
                    ? existingRight
                    : _flagJoinLocals[(succ, 1)] = NewLocal(FlagSnapshotType(_flagRight));
                Expr.EmitAs(ctx, _flagRight, rightLocal.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, rightLocal);
                snapRight ??= new LocalExpr(rightLocal);
            }
            if (_flagPrior is not null)
            {
                var priorLocal = _flagJoinLocals.TryGetValue((succ, 2), out var existingPrior)
                    ? existingPrior
                    : _flagJoinLocals[(succ, 2)] = NewLocal(_f.Int32);
                Expr.EmitAs(ctx, _flagPrior, priorLocal.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, priorLocal);
                snapPrior ??= new LocalExpr(priorLocal);
            }
        }
        ShapeCounters.Hit($"arm64-flag-inherit:snapshot:kind={_flagKind}");
        _exitFlags[block] = (_flagKind, snapLeft, snapRight, snapPrior, _flagNzcv);
    }

    private void SetFlagCompare(Expr left, Expr right)
    {
        _flagKind = FlagKind.Compare;
        _flagLeft = left;
        _flagRight = right;
        _flagPrior = null;
    }

    // Conditional compare: the prior condition must itself be exact
    // (a residue prior declines to unknown flags), and the NZCV
    // immediate is retained verbatim for the not-taken flags.
    private void SetConditionalFlags(FlagKind kind, Expr left, Expr right,
        Arm64ConditionalKind priorCond, int nzcv)
    {
        var prior = BuildFlagCompare(priorCond);
        // An exact descriptor equality against a sealed type is
        // isinst, so a conditional-compare chain of such tests (the
        // inline form of `obj is A || obj is B`) composes over the
        // isinst booleans instead of declining on the descriptor
        // markers. Each side is rewritten only on its own exact
        // proof; a non-sealed or unproven side keeps its markers
        // and declines below as before.
        if (ContainsFlagResidue(prior)
            && prior is CompareExpr priorCompare
            && TryExactKlassBool(priorCompare, out var priorBool))
        {
            prior = priorBool;
            Counter("arm64-ccmp:exact-klass-prior");
        }
        if (kind == FlagKind.ConditionalCompare
            && (ContainsFlagResidue(left) || ContainsFlagResidue(right))
            && _mem.TryResolveExactKlassCast(
                new CompareExpr(Condition.Eq, left, right), ProvenanceMarkerOf,
                out var castObj, out var castTarget, out _)
            && !ContainsFlagResidue(castObj))
        {
            left = new IsInstExpr(castObj, castTarget);
            right = new ConstExpr(0, ValueKind.I4);
            Counter("arm64-ccmp:exact-klass-inner");
        }
        // Composition re-emits the prior and inner operands; a
        // residue operand would be duplicated where the unknown
        // flag form emitted one condition residue, so decline.
        if (prior is NativeExpr || nzcv is < 0 or > 15
            || ContainsFlagResidue(prior) || ContainsFlagResidue(left)
            || ContainsFlagResidue(right))
        {
            Counter($"arm64-ccmp-decline:{kind}:prior={priorCond}"
                + $":priorform={prior.GetType().Name}"
                + $":leftform={left.GetType().Name}:rightform={right.GetType().Name}");
            SetFlagUnknown();
            return;
        }
        _flagKind = kind;
        _flagLeft = left;
        _flagRight = right;
        _flagPrior = prior;
        _flagNzcv = nzcv;
        Counter($"arm64-ccmp:{kind}:prior={priorCond}:nzcv{nzcv}");
    }

    /// <summary>
    /// An exact descriptor equality compare as the boolean
    /// <c>obj is T</c> (or its negation), on the same sealed-target
    /// proof as the single-compare form.
    /// </summary>
    private bool TryExactKlassBool(CompareExpr compare, out Expr boolean)
    {
        boolean = null!;
        if (!_mem.TryResolveExactKlassCast(compare, ProvenanceMarkerOf,
                out var obj, out var target, out var equal)
            || ContainsFlagResidue(obj))
            return false;
        boolean = new CompareExpr(equal ? Condition.Ne : Condition.Eq,
            new IsInstExpr(obj, target), new ConstExpr(0, ValueKind.I4));
        return true;
    }

    private static bool ContainsFlagResidue(Expr expr) => expr switch
    {
        NativeExpr or StackAddrPlaceholder or MarkerExpr => true,
        BinaryExpr b => ContainsFlagResidue(b.Left) || ContainsFlagResidue(b.Right),
        CompareExpr c => ContainsFlagResidue(c.Left) || ContainsFlagResidue(c.Right),
        UnaryExpr u => ContainsFlagResidue(u.Operand),
        ConvExpr cv => ContainsFlagResidue(cv.Operand),
        CondSelectExpr cs => ContainsFlagResidue(cs.Cond)
            || ContainsFlagResidue(cs.TrueVal) || ContainsFlagResidue(cs.FalseVal),
        FieldExpr f => ContainsFlagResidue(f.Instance),
        ArrayElementExpr ae => ContainsFlagResidue(ae.Array) || ContainsFlagResidue(ae.Index),
        AddressExpr ae => ContainsFlagResidue(ae.Target),
        IsInstExpr ii => ContainsFlagResidue(ii.Operand),
        _ => false,
    };

    private void SetFlagResult(Expr res, bool logical)
    {
        _flagKind = logical ? FlagKind.ResultLogical : FlagKind.ResultSignZero;
        _flagLeft = res;
        _flagRight = ZeroLike(res);
        _flagPrior = null;
    }

    private void SetFlagUnknown()
    {
        _flagKind = FlagKind.Unknown;
        _flagLeft = _flagRight = _flagPrior = null;
    }

    private static CompareExpr SimplifyCompare(Condition cond, Expr left, Expr right)
    {
        if (cond is Condition.Eq or Condition.Ne && right is ConstExpr { Value: 0 })
        {
            if (left is BinaryExpr { Op.Code: CilCode.Sub, Left: var x, Right: ConstExpr c })
                return new CompareExpr(cond, x, c);
            if (left is BinaryExpr { Op.Code: CilCode.Add, Left: var x2, Right: ConstExpr c2 })
                return new CompareExpr(cond, x2, new ConstExpr(-c2.Value, c2.Kind));
        }
        return new CompareExpr(cond, left, right);
    }

    private static bool IsBool01(Expr e) =>
        e.Type?.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
        || e is CompareExpr
        || (e is BinaryExpr { Op.Code: CilCode.And } band && (band.Right is ConstExpr { Value: 1 } || band.Left is ConstExpr { Value: 1 }))
        || (e is BinaryExpr { Op.Code: CilCode.And or CilCode.Or or CilCode.Xor } bb && IsBool01(bb.Left) && IsBool01(bb.Right))
        || (e is ConvExpr c && IsBool01(c.Operand));

    private static Expr FoldBoolBitNot(Expr e, out bool isExactBool)
    {
        if (IsBool01(e)) { isExactBool = true; return e; }
        if (e is UnaryExpr { Op.Code: CilCode.Not, Operand: var inner })
        {
            var innerFolded = FoldBoolBitNot(inner, out var ib);
            if (ib)
            {
                isExactBool = true;
                return new CompareExpr(Condition.Eq, innerFolded, new ConstExpr(0, ValueKind.I4));
            }
        }
        if (e is BinaryExpr { Op.Code: CilCode.And or CilCode.Or or CilCode.Xor } b)
        {
            var fl = FoldBoolBitNot(b.Left, out var lb);
            var fr = FoldBoolBitNot(b.Right, out var rb);
            if (lb && rb)
            {
                isExactBool = true;
                return new BinaryExpr(b.Op, fl, fr, ValueKind.I4);
            }
        }
        isExactBool = false;
        return e;
    }

    private static Expr BitTestCompare(Expr val, int bit, bool zero)
    {
        if (bit == 0)
        {
            var folded = FoldBoolBitNot(val, out var isExactBool);
            if (isExactBool)
                return new CompareExpr(zero ? Condition.Eq : Condition.Ne, folded, new ConstExpr(0, ValueKind.I4));
        }
        var k = val.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
        var masked = new BinaryExpr(CilOpCodes.And, val, new ConstExpr(1L << bit, k), k);
        return new CompareExpr(zero ? Condition.Eq : Condition.Ne, masked, new ConstExpr(0, k));
    }

}
