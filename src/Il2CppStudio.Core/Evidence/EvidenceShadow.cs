using System.Collections.Concurrent;
using System.Diagnostics;

namespace Il2CppStudio.Core.Evidence;

/// <summary>Process-wide shadow totals: fact counts, differ counts and measured overhead.</summary>
public sealed record EvidenceShadowSnapshot(
    long Methods,
    long Instructions,
    long Facts,
    long Values,
    long Places,
    long Calls,
    long Helpers,
    long Guards,
    long Regions,
    long Obligations,
    long CoveredInstructions,
    long LedgerAccountedInstructions,
    long ShadowFailures,
    double ElapsedMilliseconds,
    double HelperElapsedMilliseconds,
    IReadOnlyList<EvidenceDifferCounts> Differ);

/// <summary>
/// Shadow mode (batch 3: helpers by evidence shape): observes each lifted x64 method and the
/// runtime-helper classification after the current path has decided, builds
/// the fact graph, predicts from facts alone, and counts disagreements
/// against the current decisions. It never feeds back into
/// emission, so census output is identical with the shadow on or off; the
/// kill-switch (<see cref="EnvSwitches.NoEvidenceShadow"/>) exists to prove
/// that and to measure overhead. A shadow failure is counted, never hidden
/// and never allowed to fail the lift it observes.
/// </summary>
public static class EvidenceShadow
{
    public static bool Enabled =>
        EnvSwitches.IsOn(EnvSwitches.EvidenceShadow)
        && !EnvSwitches.IsOn(EnvSwitches.NoEvidenceShadow);

    private static long _methods;
    private static long _instructions;
    private static long _facts;
    private static long _values;
    private static long _places;
    private static long _calls;
    private static long _helpers;
    private static long _guards;
    private static long _regions;
    private static long _obligations;
    private static long _coveredInstructions;
    private static long _ledgerAccountedInstructions;
    private static long _shadowFailures;
    private static long _elapsedTicks;
    private static long _helperElapsedTicks;

    private static readonly ConcurrentDictionary<(EvidenceDecisionKind Kind, string Pair), long>
        Disagreements = new();
    private static readonly ConcurrentDictionary<(EvidenceDecisionKind Kind, string Outcome), long>
        Agreements = new();

    /// <summary>
    /// Observes one method. <paramref name="buildGraph"/> states the facts;
    /// <paramref name="currentDecisions"/> are the decisions the current path
    /// already made, in the shared outcome vocabulary;
    /// <paramref name="ledgerAccountedInstructions"/> is the provenance
    /// ledger's accounted total for the same body.
    /// </summary>
    public static void Observe(
        int instructionCount,
        Func<EvidenceGraph> buildGraph,
        IReadOnlyList<EvidenceDecision> currentDecisions,
        long ledgerAccountedInstructions)
    {
        if (!Enabled) return;
        var started = Stopwatch.GetTimestamp();
        try
        {
            var graph = buildGraph();
            Aggregate(EvidenceResolver.Predict(graph), currentDecisions);

            Interlocked.Increment(ref _methods);
            Interlocked.Add(ref _instructions, instructionCount);
            Interlocked.Add(ref _facts, graph.FactCount);
            Interlocked.Add(ref _values, graph.Values.Count);
            Interlocked.Add(ref _places, graph.Places.Count);
            Interlocked.Add(ref _calls, graph.Calls.Count);
            Interlocked.Add(ref _helpers, graph.Helpers.Count);
            Interlocked.Add(ref _guards, graph.Guards.Count);
            Interlocked.Add(ref _regions, graph.Regions.Count);
            Interlocked.Add(ref _obligations, graph.Obligations.Count);
            Interlocked.Add(ref _coveredInstructions, graph.CoveredInstructionCount(instructionCount));
            Interlocked.Add(ref _ledgerAccountedInstructions, ledgerAccountedInstructions);
        }
        catch (Exception)
        {
            // Counted and reported in the snapshot; the lift being observed
            // must never fail because its shadow did.
            Interlocked.Increment(ref _shadowFailures);
        }
        finally
        {
            Interlocked.Add(ref _elapsedTicks, Stopwatch.GetTimestamp() - started);
        }
    }

    /// <summary>
    /// Observes one runtime-helper classification (batch 3): builds the
    /// per-target helper fact graph, runs the shared kind-first cascade
    /// over it, and counts disagreements against the roles and declines
    /// the current classification already decided. Helper overhead is
    /// measured separately from the per-method shadow, so the cascade's
    /// cost is visible on its own. Observation only, like
    /// <see cref="Observe"/>: a failure is counted, never thrown into the
    /// classification it observes.
    /// </summary>
    public static void ObserveHelpers(
        Func<EvidenceGraph> buildGraph,
        IReadOnlyList<EvidenceDecision> currentDecisions)
    {
        if (!Enabled) return;
        var started = Stopwatch.GetTimestamp();
        try
        {
            var graph = buildGraph();
            Aggregate(EvidenceResolver.Predict(graph), currentDecisions);
            Interlocked.Add(ref _facts, graph.FactCount);
            Interlocked.Add(ref _helpers, graph.Helpers.Count);
            Interlocked.Add(ref _obligations, graph.Obligations.Count);
        }
        catch (Exception)
        {
            Interlocked.Increment(ref _shadowFailures);
        }
        finally
        {
            var elapsed = Stopwatch.GetTimestamp() - started;
            Interlocked.Add(ref _elapsedTicks, elapsed);
            Interlocked.Add(ref _helperElapsedTicks, elapsed);
        }
    }

    private static void Aggregate(
        IReadOnlyList<EvidenceDecision> shadow,
        IReadOnlyList<EvidenceDecision> currentDecisions)
    {
        foreach (var counts in EvidenceDiffer.Compare(shadow, currentDecisions))
        {
            if (counts.Agreements is not null)
                foreach (var (outcome, count) in counts.Agreements)
                    Agreements.AddOrUpdate((counts.Kind, outcome), count, (_, n) => n + count);
            foreach (var (pair, count) in counts.Disagreements)
                Disagreements.AddOrUpdate((counts.Kind, pair), count, (_, n) => n + count);
        }
    }

    public static EvidenceShadowSnapshot Snapshot()
    {
        var differ = Enum.GetValues<EvidenceDecisionKind>()
            .Select(kind => new EvidenceDifferCounts(
                kind,
                Agreements.Where(kv => kv.Key.Kind == kind).Sum(kv => kv.Value),
                Disagreements
                    .Where(kv => kv.Key.Kind == kind)
                    .ToDictionary(kv => kv.Key.Pair, kv => kv.Value, StringComparer.Ordinal),
                Agreements
                    .Where(kv => kv.Key.Kind == kind)
                    .ToDictionary(kv => kv.Key.Outcome, kv => kv.Value, StringComparer.Ordinal)))
            .ToList();
        return new EvidenceShadowSnapshot(
            Interlocked.Read(ref _methods),
            Interlocked.Read(ref _instructions),
            Interlocked.Read(ref _facts),
            Interlocked.Read(ref _values),
            Interlocked.Read(ref _places),
            Interlocked.Read(ref _calls),
            Interlocked.Read(ref _helpers),
            Interlocked.Read(ref _guards),
            Interlocked.Read(ref _regions),
            Interlocked.Read(ref _obligations),
            Interlocked.Read(ref _coveredInstructions),
            Interlocked.Read(ref _ledgerAccountedInstructions),
            Interlocked.Read(ref _shadowFailures),
            Interlocked.Read(ref _elapsedTicks) * 1000.0 / Stopwatch.Frequency,
            Interlocked.Read(ref _helperElapsedTicks) * 1000.0 / Stopwatch.Frequency,
            differ);
    }

    /// <summary>Writes the generic differ and overhead table to stderr; a no-op when disabled.</summary>
    public static void DumpToStderr()
    {
        if (!Enabled) return;
        var s = Snapshot();
        Console.Error.WriteLine("=== evidence shadow (batch 3 helpers, no behaviour change) ===");
        Console.Error.WriteLine(
            $"methods {s.Methods} instructions {s.Instructions} facts {s.Facts} " +
            $"(values {s.Values} places {s.Places} calls {s.Calls} helpers {s.Helpers} guards {s.Guards} regions {s.Regions}) " +
            $"obligations {s.Obligations} failures {s.ShadowFailures}");
        Console.Error.WriteLine(
            $"fact-covered instructions {s.CoveredInstructions} ledger-accounted {s.LedgerAccountedInstructions} " +
            $"shadow elapsed {s.ElapsedMilliseconds:F1} ms (helpers {s.HelperElapsedMilliseconds:F1} ms)");
        foreach (var counts in s.Differ)
        {
            Console.Error.WriteLine(
                $"{counts.Kind}: agreed {counts.Agreed} disagreed {counts.Disagreed} of {counts.Total}");
            if (counts.Agreements is not null)
                foreach (var (outcome, count) in counts.Agreements
                             .OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key, StringComparer.Ordinal))
                    Console.Error.WriteLine($"  {count,8}  agreed {outcome}");
            foreach (var (pair, count) in counts.Disagreements
                         .OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key, StringComparer.Ordinal))
                Console.Error.WriteLine($"  {count,8}  {pair}");
        }
    }
}
