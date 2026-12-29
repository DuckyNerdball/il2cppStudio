using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic marker-provenance joins: a klass/TypeInfo marker keeps
/// its identity through spill/join locals only when every
/// predecessor carries the same marker; any missing or different
/// identity poisons the join so consumers decline instead of
/// inheriting whichever predecessor spilled last.
/// </summary>
public sealed class Arm64MarkerJoinTests
{
    private static MarkerExpr TypeInfo(int index) =>
        new(MarkerKind.TypeInfo, index, "type_info");

    [Fact]
    public void AllPredecessorsAgree_KeepsMarker()
    {
        var marker = JoinMarkerDecision([TypeInfo(7), TypeInfo(7), TypeInfo(7)]);
        Assert.NotNull(marker);
        Assert.Equal(MarkerKind.TypeInfo, marker.Marker);
        Assert.Equal(7, marker.Index);
    }

    [Fact]
    public void SinglePredecessor_KeepsMarker()
    {
        Assert.NotNull(JoinMarkerDecision([TypeInfo(3)]));
    }

    [Fact]
    public void MissingIdentityOnOnePredecessor_PoisonsJoin()
    {
        Assert.Null(JoinMarkerDecision([TypeInfo(7), null]));
        Assert.Null(JoinMarkerDecision([null, TypeInfo(7)]));
    }

    [Fact]
    public void DifferentMarkerIndex_PoisonsJoin()
    {
        Assert.Null(JoinMarkerDecision([TypeInfo(7), TypeInfo(8)]));
    }

    [Fact]
    public void DifferentMarkerKind_PoisonsJoin()
    {
        Assert.Null(JoinMarkerDecision(
            [TypeInfo(7), new MarkerExpr(MarkerKind.StaticFields, 7, "static_fields")]));
    }

    [Fact]
    public void NoPredecessors_Declines()
    {
        Assert.Null(JoinMarkerDecision([]));
        Assert.Null(JoinMarkerDecision([null]));
    }

    [Fact]
    public void ReceiverKlassMarkers_DifferentReceivers_PoisonJoin()
    {
        // Klass markers with no type index are identified by their
        // receiver: two receivers' klass values are different
        // identities even though kind and index match.
        var a = new MarkerExpr(MarkerKind.Klass, -1, "klass",
            new ConstExpr(1, ValueKind.I8));
        var b = new MarkerExpr(MarkerKind.Klass, -1, "klass",
            new ConstExpr(2, ValueKind.I8));
        var same = new MarkerExpr(MarkerKind.Klass, -1, "klass",
            new ConstExpr(1, ValueKind.I8));
        Assert.Null(JoinMarkerDecision([a, b]));
        Assert.NotNull(JoinMarkerDecision([a, same]));
        Assert.Null(JoinMarkerDecision(
            [a, new MarkerExpr(MarkerKind.Klass, -1, "klass")]));
    }

    private static MarkerExpr? JoinMarkerDecision(MarkerExpr?[] predMarkers) =>
        Arm64BlockTranslator.JoinMarkerDecision(predMarkers);
}
