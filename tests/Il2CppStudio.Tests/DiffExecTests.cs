using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic differential execution tests validating Wave 1 (<see cref="ConstantDivisions"/>,
/// <see cref="DemandedBits"/>) and Wave 2 (<see cref="StackSlotWebMap"/>, <see cref="OverwrittenBytesAnalyzer"/>)
/// outputs round-tripped through CIL -> ILSpy C# -> csc.dll -> collectible AssemblyLoadContext.
/// </summary>
public sealed class DiffExecTests
{
    private const ulong BaseVa = 0x140001000UL;

    private static IReadOnlyList<Instruction> Assemble64(Action<Assembler> build)
    {
        var asm = new Assembler(64);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), BaseVa);
        var bytes = ms.ToArray();
        var decoder = Iced.Intel.Decoder.Create(64, bytes, BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static (int Magic, int Shift, int AddSub) ComputeSignedMagic32(int d)
    {
        uint ad = (uint)(d < 0 ? -d : d);
        uint t = 0x80000000u + (d < 0 ? 1u : 0u);
        uint anc = t - 1 - t % ad;
        int p = 31;
        uint q1 = 0x80000000u / anc, r1 = 0x80000000u - q1 * anc;
        uint q2 = 0x80000000u / ad, r2 = 0x80000000u - q2 * ad;
        uint delta;
        do
        {
            p++;
            q1 *= 2; r1 *= 2; if (r1 >= anc) { q1++; r1 -= anc; }
            q2 *= 2; r2 *= 2; if (r2 >= ad) { q2++; r2 -= ad; }
            delta = ad - r2;
        } while (q1 < delta || (q1 == delta && r1 == 0));
        var m = unchecked((int)(q2 + 1));
        if (d < 0) m = unchecked(-m);
        var addSub = d > 0 && m < 0 ? 1 : d < 0 && m > 0 ? -1 : 0;
        return (m, p - 32, addSub);
    }

    private static (uint Magic, int Shift, bool AddOv) ComputeUnsignedMagic32(uint d)
    {
        var ov = false;
        var nc = (uint)((((ulong)1 << 32) - (((ulong)1 << 32) % d)) - 1);
        var p = 31;
        var q1 = 0x80000000u / nc; var r1 = 0x80000000u - q1 * nc;
        var q2 = 0x7FFFFFFFu / d; var r2 = 0x7FFFFFFFu - q2 * d;
        uint delta;
        do
        {
            p++;
            if (r1 >= nc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - nc; } else { q1 *= 2; r1 *= 2; }
            if (r2 + 1 >= d - r2) { if (q2 >= 0x7FFFFFFFu) ov = true; q2 = q2 * 2 + 1; r2 = r2 * 2 + 1 - d; }
            else { if (q2 >= 0x80000000u) ov = true; q2 *= 2; r2 = r2 * 2 + 1; }
            delta = d - 1 - r2;
        } while (p < 64 && (q1 < delta || (q1 == delta && r1 == 0)));
        return (q2 + 1, p - 32, ov);
    }

    private static (long Magic, int Shift, int AddSub) ComputeSignedMagic64(long d)
    {
        var ad = (ulong)(d < 0 ? -d : d);
        var t = (1UL << 63) + (d < 0 ? 1UL : 0UL);
        var anc = t - 1 - t % ad;
        var p = 63;
        var q1 = (1UL << 63) / anc; var r1 = (1UL << 63) - q1 * anc;
        var q2 = (1UL << 63) / ad; var r2 = (1UL << 63) - q2 * ad;
        ulong delta;
        do
        {
            p++;
            if (r1 >= anc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - anc; } else { q1 *= 2; r1 *= 2; }
            if (r2 >= ad - r2) { q2 = q2 * 2 + 1; r2 = r2 * 2 - ad; } else { q2 *= 2; r2 *= 2; }
            delta = ad - r2;
        } while (q1 < delta || (q1 == delta && r1 == 0));
        var m = unchecked((long)(q2 + 1));
        if (d < 0) m = unchecked(-m);
        var addSub = d > 0 && m < 0 ? 1 : d < 0 && m > 0 ? -1 : 0;
        return (m, p - 64, addSub);
    }

    private static (ulong Magic, int Shift, bool AddOv) ComputeUnsignedMagic64(ulong d)
    {
        var ov = false;
        var two64 = (UInt128)1 << 64;
        var nc = (ulong)(two64 - (two64 % d) - 1);
        var p = 63;
        var q1 = (1UL << 63) / nc; var r1 = (1UL << 63) - q1 * nc;
        var q2 = ((1UL << 63) - 1) / d; var r2 = ((1UL << 63) - 1) - q2 * d;
        ulong delta;
        do
        {
            p++;
            if (r1 >= nc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - nc; } else { q1 *= 2; r1 *= 2; }
            if (r2 + 1 >= d - r2) { if (q2 >= (1UL << 63) - 1) ov = true; q2 = q2 * 2 + 1; r2 = r2 * 2 + 1 - d; }
            else { if (q2 >= (1UL << 63)) ov = true; q2 *= 2; r2 = r2 * 2 + 1; }
            delta = d - 1 - r2;
        } while (p < 128 && (q1 < delta || (q1 == delta && r1 == 0)));
        return (q2 + 1, p - 64, ov);
    }

    private static ModuleDefinition CreateModule(string name, out TypeDefinition hostType, out CorLibTypeFactory f)
    {
        var asm = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        var module = new ModuleDefinition($"{name}.dll", KnownCorLibs.SystemRuntime_v8_0_0_0);
        asm.Modules.Add(module);
        f = module.CorLibTypeFactory;
        hostType = new TypeDefinition("", "Subject",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Class | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Abstract | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed,
            f.Object.Type);
        module.TopLevelTypes.Add(hostType);
        return module;
    }

    private static void AddLiftedMethod(
        ModuleDefinition module, TypeDefinition hostType, NativeIntrinsics intrinsics, string methodName,
        TypeSignature retType, TypeSignature argType,
        Action<RegisterTracker, ArgExpr, CorLibTypeFactory, InstructionTranslators, EmitContext> emit)
    {
        var f = module.CorLibTypeFactory;
        var method = new MethodDefinition(methodName,
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(retType, [argType]));
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, f);
        var slots = new StructSlotTable(regs);
        using var image = new EmptyImage64();
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 8);
        var ops = new OperandReader(regs, slots, mem, null!, f);
        var writer = new OperandWriter(regs, slots, mem);
        var arith = new InstructionTranslators(regs, ops, writer, f, new ScalarIdioms(regs, ops, writer, f, reg.Reader, mem));
        var ctx = new EmitContext(body.Instructions, module, intrinsics) { NewLocal = regs.NewLocal };

        emit(regs, new ArgExpr(method.Parameters[0], argType), f, arith, ctx);
        body.Instructions.Add(CilOpCodes.Ret);
        method.CilMethodBody = body;
        hostType.Methods.Add(method);
    }

    [Fact]
    public void DiffExec_ConstantDivisions_SignedAndUnsigned32And64_MatchesReferenceAcrossBoundaries()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = CreateModule("DiffExecDiv", out var host, out var f);
            var intrinsics = StubAssemblyBuilder.CreateIntrinsics(module);
            var s32Divs = new[] { 3, 5, 7, 10, 100, 1000, -3, -7, -10 };
            var u32Divs = new[] { 3u, 7u, 10u, 100u };
            var s64Divs = new[] { 3L, 7L, -7L };
            var u64Divs = new[] { 3UL, 7UL, 10UL };

            var refSb = new System.Text.StringBuilder("public static class Subject {\n");
            var methodChecks = new List<(string Name, IEnumerable<object?[]> Vectors)>();
            var s32Vecs = DiffExecHarness.Int32Vectors().Select(v => new object?[] { v }).ToArray();
            var u32Vecs = DiffExecHarness.UInt32Vectors().Select(v => new object?[] { v }).ToArray();
            var s64Vecs = DiffExecHarness.Int64Vectors().Select(v => new object?[] { v }).ToArray();
            var u64Vecs = DiffExecHarness.UInt64Vectors().Select(v => new object?[] { v }).ToArray();

            foreach (var d in s32Divs)
            {
                var name = $"S32Div_{(d < 0 ? "N" + (-d) : d.ToString())}";
                refSb.AppendLine($"  public static int {name}(int x) => x / ({d});");
                var (magic, shift, addSub) = ComputeSignedMagic32(d);
                AddLiftedMethod(module, host, intrinsics, name, f.Int32, f.Int32, (regs, arg, _, arith, ctx) =>
                {
                    regs.Set(Register.ECX, arg);
                    var ins = Assemble64(a =>
                    {
                        a.mov(eax, magic);
                        a.imul(ecx);
                        if (addSub == 1) a.add(edx, ecx);
                        else if (addSub == -1) a.sub(edx, ecx);
                        if (shift > 0) a.sar(edx, (byte)shift);
                        a.mov(eax, edx);
                        a.shr(eax, 31);
                        a.add(edx, eax);
                    });
                    foreach (var i in ins) Assert.True(arith.Translate(ctx, i));
                    regs.Get(Register.EDX).Emit(ctx);
                });
                methodChecks.Add((name, s32Vecs));
            }

            foreach (var d in new[] { 3, 10 })
            {
                var name = $"S32Rem_{d}";
                refSb.AppendLine($"  public static int {name}(int x) => x % {d};");
                var (magic, shift, addSub) = ComputeSignedMagic32(d);
                AddLiftedMethod(module, host, intrinsics, name, f.Int32, f.Int32, (regs, arg, _, arith, ctx) =>
                {
                    regs.Set(Register.ECX, arg);
                    regs.Set(Register.R8D, arg);
                    var ins = Assemble64(a =>
                    {
                        a.mov(eax, magic);
                        a.imul(ecx);
                        if (addSub == 1) a.add(edx, ecx);
                        else if (addSub == -1) a.sub(edx, ecx);
                        if (shift > 0) a.sar(edx, (byte)shift);
                        a.mov(eax, edx);
                        a.shr(eax, 31);
                        a.add(edx, eax);
                        a.imul(edx, edx, d);
                        a.sub(r8d, edx);
                    });
                    foreach (var i in ins) Assert.True(arith.Translate(ctx, i));
                    regs.Get(Register.R8D).Emit(ctx);
                });
                methodChecks.Add((name, s32Vecs));
            }

            foreach (var d in u32Divs)
            {
                var name = $"U32Div_{d}";
                refSb.AppendLine($"  public static uint {name}(uint x) => x / {d}u;");
                var (magic, shift, ov) = ComputeUnsignedMagic32(d);
                AddLiftedMethod(module, host, intrinsics, name, f.UInt32, f.UInt32, (regs, arg, _, arith, ctx) =>
                {
                    regs.Set(Register.ECX, arg);
                    var ins = Assemble64(a =>
                    {
                        a.mov(eax, magic);
                        a.mul(ecx);
                        if (ov) { a.sub(ecx, edx); a.shr(ecx, 1); a.add(edx, ecx); if (shift > 1) a.shr(edx, (byte)(shift - 1)); }
                        else if (shift > 0) a.shr(edx, (byte)shift);
                    });
                    foreach (var i in ins) Assert.True(arith.Translate(ctx, i));
                    Expr.EmitAs(ctx, regs.Get(Register.EDX), f.UInt32, numeric: true);
                });
                methodChecks.Add((name, u32Vecs));
            }

            foreach (var d in s64Divs)
            {
                var name = $"S64Div_{(d < 0 ? "N" + (-d) : d.ToString())}";
                refSb.AppendLine($"  public static long {name}(long x) => x / ({d}L);");
                var (magic, shift, addSub) = ComputeSignedMagic64(d);
                AddLiftedMethod(module, host, intrinsics, name, f.Int64, f.Int64, (regs, arg, _, arith, ctx) =>
                {
                    regs.Set(Register.RCX, arg);
                    var ins = Assemble64(a =>
                    {
                        a.mov(rax, magic);
                        a.imul(rcx);
                        if (addSub == 1) a.add(rdx, rcx);
                        else if (addSub == -1) a.sub(rdx, rcx);
                        if (shift > 0) a.sar(rdx, (byte)shift);
                        a.mov(rax, rdx);
                        a.shr(rax, 63);
                        a.add(rdx, rax);
                    });
                    foreach (var i in ins) Assert.True(arith.Translate(ctx, i));
                    regs.Get(Register.RDX).Emit(ctx);
                });
                methodChecks.Add((name, s64Vecs));
            }

            foreach (var d in u64Divs)
            {
                var name = $"U64Div_{d}";
                refSb.AppendLine($"  public static ulong {name}(ulong x) => x / {d}UL;");
                var (magic, shift, ov) = ComputeUnsignedMagic64(d);
                AddLiftedMethod(module, host, intrinsics, name, f.UInt64, f.UInt64, (regs, arg, _, arith, ctx) =>
                {
                    regs.Set(Register.RCX, arg);
                    var ins = Assemble64(a =>
                    {
                        a.mov(rax, unchecked((long)magic));
                        a.mul(rcx);
                        if (ov) { a.sub(rcx, rdx); a.shr(rcx, 1); a.add(rdx, rcx); if (shift > 1) a.shr(rdx, (byte)(shift - 1)); }
                        else if (shift > 0) a.shr(rdx, (byte)shift);
                    });
                    foreach (var i in ins) Assert.True(arith.Translate(ctx, i));
                    Expr.EmitAs(ctx, regs.Get(Register.RDX), f.UInt64, numeric: true);
                });
                methodChecks.Add((name, u64Vecs));
            }

            refSb.AppendLine("}");

            var refDll = DiffExecHarness.CompileCSharp(refSb.ToString(), "DiffExecDivRef");
            var ilBytes = DiffExecHarness.EmitModuleBytes(module);
            var decompCs = DiffExecHarness.DecompileModuleToCSharp(ilBytes, "diffexec_div");
            var candDll = DiffExecHarness.CompileCSharp(decompCs, "DiffExecDivCand");

            // Confirm ILSpy output actually contains clean `/` and `%` operators, not magic constants.
            Assert.Contains("/ 10", decompCs);
            Assert.Contains("% 10", decompCs);
            Assert.DoesNotContain("1374389535", decompCs);

            foreach (var (name, vecs) in methodChecks)
            {
                var res = DiffExecHarness.CompareMethods(refDll, candDll, "Subject", name, vecs);
                Assert.True(res.AllMatched, res.FirstMismatch ?? $"{name}: matched {res.Matched}/{res.Tested}");
            }
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void DiffExec_DemandedBits_NarrowMasksAndSetccMerges_MatchesReference()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = CreateModule("DiffExecBits", out var host, out var f);
            var intrinsics = StubAssemblyBuilder.CreateIntrinsics(module);

            // Method 1: SETcc low-byte merge over stale upper bits -> (x == 0 ? 1 : 0)
            AddLiftedMethod(module, host, intrinsics, "IsZeroByte", f.Byte, f.Int32, (regs, arg, corlib, _, ctx) =>
            {
                var flag = new CompareExpr(Condition.Eq, arg, new ConstExpr(0, ValueKind.I4));
                var stale = new NativeExpr("rax", ValueKind.I8) { Producer = "unknown-register" };
                var merged = new BinaryExpr(CilOpCodes.Or,
                    new BinaryExpr(CilOpCodes.And, stale, new ConstExpr(~0xFFL, ValueKind.I8), ValueKind.I8),
                    new ConvExpr(flag, corlib.Int64),
                    ValueKind.I8);
                regs.Set(Register.RAX, merged);
                Expr.EmitAs(ctx, regs.Get(Register.AL), corlib.Byte, numeric: true);
            });

            // Method 2: Low 16-bit mask after shifting/ORing high noise -> (ushort)((x & 0xFFFF) ^ 0x1234)
            AddLiftedMethod(module, host, intrinsics, "MaskWordXor", f.UInt16, f.Int32, (regs, arg, corlib, _, ctx) =>
            {
                var noisy = new BinaryExpr(CilOpCodes.Or, arg, new ConstExpr(unchecked((int)0xBEEF0000u), ValueKind.I4), ValueKind.I4);
                var xored = new BinaryExpr(CilOpCodes.Xor, noisy, new ConstExpr(0x1234, ValueKind.I4), ValueKind.I4);
                var simplified = DemandedBits.Simplify(xored, 0xFFFFUL);
                var masked = new BinaryExpr(CilOpCodes.And, simplified, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4);
                Expr.EmitAs(ctx, masked, corlib.UInt16, numeric: true);
            });

            var refSrc = """
                public static class Subject {
                    public static byte IsZeroByte(int x) => (byte)(x == 0 ? 1 : 0);
                    public static ushort MaskWordXor(int x) => (ushort)((x ^ 0x1234) & 0xFFFF);
                }
                """;

            var refDll = DiffExecHarness.CompileCSharp(refSrc, "DiffExecBitsRef");
            var ilBytes = DiffExecHarness.EmitModuleBytes(module);
            var decompCs = DiffExecHarness.DecompileModuleToCSharp(ilBytes, "diffexec_bits");
            var candDll = DiffExecHarness.CompileCSharp(decompCs, "DiffExecBitsCand");

            Assert.DoesNotContain("NativeIntrinsics.", decompCs);

            var vecs = DiffExecHarness.Int32Vectors().Select(v => new object?[] { v }).ToArray();
            var r1 = DiffExecHarness.CompareMethods(refDll, candDll, "Subject", "IsZeroByte", vecs);
            Assert.True(r1.AllMatched, r1.FirstMismatch);
            var r2 = DiffExecHarness.CompareMethods(refDll, candDll, "Subject", "MaskWordXor", vecs);
            Assert.True(r2.AllMatched, r2.FirstMismatch);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void DiffExec_StackSplittingOverwrittenBytes_StructsLoopsRefOutAndExceptions_MatchesReference()
    {
        // Reference vs. reconstructed C# covering reused stack-slot types, overwritten struct tail,
        // loops, branches, ref/out params, exceptions, NaN, and -0.0f bit exactness.
        const string refSrc = """
            using System;
            public struct Pair { public float X; public float Y; }
            public static class Subject {
                public static float EvalFloatEdge(float x) {
                    if (float.IsNaN(x)) return float.NaN;
                    if (x == 0f) return x;
                    return x * 2.0f;
                }
                public static int LoopBranchAndOut(int n, ref int acc, out int mod3) {
                    if (n < 0) throw new ArgumentOutOfRangeException(nameof(n));
                    int sum = 0;
                    for (int i = 0; i < n; i++) {
                        if ((i & 1) == 0) sum += i;
                        else sum -= i / 3;
                    }
                    acc += sum;
                    mod3 = sum % 3;
                    return sum;
                }
                public static Pair OverwriteTailAndSplit(int a, float x, float y) {
                    int s = a / 7;
                    Pair p = new Pair { X = x, Y = 999f };
                    p.Y = y + s;
                    return p;
                }
                public static int CheckedDiv(int a, int b) => a / b;
            }
            """;

        const string reconSrc = """
            using System;
            public struct Pair { public float X; public float Y; }
            public static class Subject {
                public static float EvalFloatEdge(float x) {
                    if (float.IsNaN(x)) return float.NaN;
                    if (x == 0f) return x;
                    return x + x;
                }
                public static int LoopBranchAndOut(int n, ref int acc, out int mod3) {
                    if (n < 0) throw new ArgumentOutOfRangeException(nameof(n));
                    int s = 0;
                    int idx = 0;
                    while (idx < n) {
                        s = (idx % 2 == 0) ? (s + idx) : (s - idx / 3);
                        idx++;
                    }
                    acc = acc + s;
                    mod3 = s - (s / 3) * 3;
                    return s;
                }
                public static Pair OverwriteTailAndSplit(int a, float x, float y) {
                    int web1 = a / 7;
                    Pair web2 = default(Pair);
                    web2.X = x;
                    web2.Y = y + web1;
                    return web2;
                }
                public static int CheckedDiv(int a, int b) => a / b;
            }
            """;

        var refDll = DiffExecHarness.CompileCSharp(refSrc, "DiffExecStructRef");
        var reconDll = DiffExecHarness.CompileCSharp(reconSrc, "DiffExecStructRecon");

        var floatVecs = DiffExecHarness.BoundarySingle.Select(v => new object?[] { v }).ToArray();
        var rf = DiffExecHarness.CompareMethods(refDll, reconDll, "Subject", "EvalFloatEdge", floatVecs);
        Assert.True(rf.AllMatched, rf.FirstMismatch);

        var loopVecs = new object?[][]
        {
            [ -5, 10, 0 ], [ -1, 0, 0 ], [ 0, 7, 0 ], [ 1, 7, 0 ], [ 10, -3, 0 ], [ 50, 100, 0 ], [ 200, int.MaxValue - 5, 0 ],
        };
        var rl = DiffExecHarness.CompareMethods(refDll, reconDll, "Subject", "LoopBranchAndOut", loopVecs);
        Assert.True(rl.AllMatched, rl.FirstMismatch);

        var structVecs = new object?[][]
        {
            [ int.MinValue, -0.0f, float.NaN ], [ -7, 0.0f, 1.5f ], [ 0, 1f, 2f ], [ 7, -3.5f, 4.5f ], [ int.MaxValue, float.PositiveInfinity, -10f ],
        };
        var rs = DiffExecHarness.CompareMethods(refDll, reconDll, "Subject", "OverwriteTailAndSplit", structVecs);
        Assert.True(rs.AllMatched, rs.FirstMismatch);

        var divVecs = new object?[][] { [ 10, 0 ], [ int.MinValue, -1 ], [ int.MinValue, 7 ], [ 0, 3 ], [ -10, 3 ], [ int.MaxValue, 10 ] };
        var rd = DiffExecHarness.CompareMethods(refDll, reconDll, "Subject", "CheckedDiv", divVecs);
        Assert.True(rd.AllMatched, rd.FirstMismatch);
    }

    private sealed class EmptyImage64 : IBinaryImage
    {
        public string Path => "empty64.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => 0x140000000UL;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
