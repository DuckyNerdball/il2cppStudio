using System.Collections.Concurrent;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Why a compile-fixup family declined to rewrite a candidate shape.</summary>
internal enum FixupDeclineReason
{
    NoWitness,
    Disagreement,
    UnboundGeneric,
    ConversionExists,
    Scope,
    Other,
}

/// <summary>
/// Opt-in applied/declined counters per compile-fixup family, keyed by the
/// existing pass names. Counting is gated on the export profiler switch, so
/// with profiling off every call is one static field read and output is
/// unchanged. Families record an outcome only where the decision is already
/// proven in code; a decline stays visible residue, never a silent rewrite.
/// </summary>
internal static class FixupCounters
{
    internal sealed class Family
    {
        public long Runs;
        public long Applied;
        public long Declined;
        public readonly ConcurrentDictionary<FixupDeclineReason, long> DeclinedByReason = new();
    }

    private static readonly ConcurrentDictionary<string, Family> Families = new(StringComparer.Ordinal);

    public static void RecordRun(string family)
    {
        if (!ExportProfiler.Enabled) return;
        Interlocked.Increment(ref Families.GetOrAdd(family, static _ => new Family()).Runs);
    }

    public static void RecordApplied(string family)
    {
        if (!ExportProfiler.Enabled) return;
        Interlocked.Increment(ref Families.GetOrAdd(family, static _ => new Family()).Applied);
    }

    public static void RecordDeclined(string family, FixupDeclineReason reason)
    {
        if (!ExportProfiler.Enabled) return;
        var entry = Families.GetOrAdd(family, static _ => new Family());
        Interlocked.Increment(ref entry.Declined);
        entry.DeclinedByReason.AddOrUpdate(reason, 1, static (_, old) => old + 1);
    }

    public static IReadOnlyDictionary<string, Family> Snapshot() =>
        new Dictionary<string, Family>(Families, StringComparer.Ordinal);

    public static void Reset() => Families.Clear();

    public static IEnumerable<string> ReportLines() =>
        Families.OrderBy(kv => kv.Key, StringComparer.Ordinal).Select(kv =>
        {
            var f = kv.Value;
            var reasons = f.DeclinedByReason.IsEmpty
                ? ""
                : " (" + string.Join(", ", f.DeclinedByReason
                    .OrderBy(r => r.Key.ToString(), StringComparer.Ordinal)
                    .Select(r => $"{r.Key}={r.Value}")) + ")";
            return $"      · Fixup {kv.Key}: runs={Volatile.Read(ref f.Runs)} applied={Volatile.Read(ref f.Applied)} declined={Volatile.Read(ref f.Declined)}{reasons}";
        });
}
