using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Xunit;

namespace Il2CppStudio.Tests;

// ExportProfiler.Enabled and the counter registry are process-global: while
// profiling is on, any compile-fixup pass running beside this test records
// its own family into the snapshot, and this test's Reset would clear a
// neighbour's counts. Run in the shared non-parallel collection so no other
// test executes beside it.
[Collection(EnvironmentSwitchCollection.Name)]
public sealed class FixupCountersTests
{
    [Fact]
    public void Counters_RecordOnlyWhenProfilingEnabled()
    {
        var wasEnabled = ExportProfiler.Enabled;
        try
        {
            FixupCounters.Reset();
            ExportProfiler.Enabled = false;
            FixupCounters.RecordRun("Family.Apply");
            FixupCounters.RecordApplied("Family.Apply");
            FixupCounters.RecordDeclined("Family.Apply", FixupDeclineReason.NoWitness);
            Assert.Empty(FixupCounters.Snapshot());

            ExportProfiler.Enabled = true;
            FixupCounters.RecordRun("Family.Apply");
            FixupCounters.RecordApplied("Family.Apply");
            FixupCounters.RecordDeclined("Family.Apply", FixupDeclineReason.NoWitness);
            FixupCounters.RecordDeclined("Family.Apply", FixupDeclineReason.NoWitness);
            var family = Assert.Single(FixupCounters.Snapshot()).Value;
            Assert.Equal(1, family.Runs);
            Assert.Equal(1, family.Applied);
            Assert.Equal(2, family.Declined);
            Assert.Equal(2, family.DeclinedByReason[FixupDeclineReason.NoWitness]);
            Assert.Contains("runs=1 applied=1 declined=2 (NoWitness=2)",
                Assert.Single(FixupCounters.ReportLines()));
        }
        finally
        {
            ExportProfiler.Enabled = wasEnabled;
            FixupCounters.Reset();
        }
    }
}
