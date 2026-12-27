using System.CommandLine;
using System.Text.Json.Nodes;
using Il2CppStudio.Core;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// <c>switches [--json]</c>: list every registered <c>IL2CPPSTUDIO_*</c>
/// environment switch with its kind, purpose, default and current state.
/// States only, never values, so the listing is safe to paste into a report.
/// Unknown <c>IL2CPPSTUDIO_*</c> names in the environment are called out:
/// they change nothing and are almost always a typo.
/// </summary>
internal static class SwitchCommands
{
    public static Command Switches(Option<bool> json)
    {
        var cmd = new Command("switches",
            "List registered IL2CPPSTUDIO_* environment switches (kind, purpose, default, current state).");
        cmd.SetAction(pr =>
        {
            var states = EnvSwitches.Describe();
            var unknown = EnvSwitches.UnknownNames();
            if (pr.GetValue(json))
            {
                var payload = new JsonObject
                {
                    ["switches"] = new JsonArray(states.Select(s => (JsonNode)new JsonObject
                    {
                        ["name"] = s.Switch.Name,
                        ["kind"] = s.Switch.Kind.ToString(),
                        ["purpose"] = s.Switch.Purpose,
                        ["default"] = s.Switch.Default,
                        ["owner"] = s.Switch.Owner,
                        ["addedIn"] = s.Switch.AddedIn,
                        ["expiry"] = s.Switch.Expiry,
                        ["documented"] = s.Switch.Documented,
                        ["state"] = s.State,
                        ["nonDefault"] = s.NonDefault,
                    }).ToArray()),
                    ["unknownNames"] = new JsonArray(
                        unknown.Select(k => (JsonNode)JsonValue.Create(k)!).ToArray()),
                };
                Console.WriteLine(payload.ToJsonString(
                    new System.Text.Json.JsonSerializerOptions { WriteIndented = true }));
                return 0;
            }

            var styled = CliStyle.IsEnabled(false);
            foreach (var group in states.GroupBy(s => s.Switch.Kind).OrderBy(g => g.Key))
            {
                Console.WriteLine(CliStyle.Header($"{group.Key}:", styled));
                foreach (var s in group)
                {
                    var marker = s.NonDefault ? CliStyle.BadgeWarn("*", styled) : " ";
                    var stateText = s.NonDefault ? CliStyle.BadgeWarn($"[{s.State}]", styled) : CliStyle.Muted($"[{s.State}]", styled);
                    Console.WriteLine(
                        $" {marker} {s.Switch.Name} {stateText} default: {s.Switch.Default}");
                    Console.WriteLine(CliStyle.Muted($"     {s.Switch.Purpose} (owner: {s.Switch.Owner})", styled));
                    if (s.Switch.Expiry is { } expiry)
                        Console.WriteLine(CliStyle.Muted($"     expiry: {expiry}", styled));
                }
            }
            Console.WriteLine(CliStyle.Muted("* = non-default in this process. Values are never shown.", styled));
            if (unknown.Count > 0)
                Console.WriteLine(CliStyle.BadgeWarn(
                    $"Unknown switch name(s) in the environment (ignored, likely a typo): {string.Join(", ", unknown)}", styled));
            return 0;
        });
        return cmd;
    }
}
