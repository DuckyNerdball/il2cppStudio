using System.CommandLine;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

internal sealed record CliCachePathOutput(string Root, bool Exists);

/// <summary>
/// <c>cache [--path] [--size] [--clear] [--json]</c>: inspect or safely clear
/// Il2CppStudio's private on-disk caches strictly under <see cref="SecureCache.Root"/>.
/// </summary>
internal static class CacheCommands
{
    public static Command Cache(Option<bool> json)
    {
        var pathOpt = new Option<bool>("--path") { Description = "Print the cache root directory path." };
        var sizeOpt = new Option<bool>("--size") { Description = "Show per-bucket cache file counts and sizes (default action)." };
        var clearOpt = new Option<bool>("--clear") { Description = "Safely delete cached entries under the cache root (refusing symlinks)." };
        var cmd = new Command("cache", "Inspect or safely clear private on-disk caches under the user cache root.")
            { pathOpt, sizeOpt, clearOpt };

        cmd.SetAction(pr =>
        {
            var jsonMode = pr.GetValue(json);
            var showPath = pr.GetValue(pathOpt);
            var doClear = pr.GetValue(clearOpt);
            var styled = CliStyle.IsEnabled(jsonMode);

            if (doClear)
            {
                var cleared = CacheManager.Clear();
                if (jsonMode)
                {
                    CliHost.WriteJson(cleared, CliHost.JsonContext.CacheClearResult);
                    return 0;
                }
                Console.WriteLine(CliStyle.Header("Cache Clear", styled));
                Console.WriteLine($"  Root    : {cleared.Root}");
                Console.WriteLine($"  Removed : {cleared.FilesRemoved:N0} file(s), {cleared.DirectoriesRemoved:N0} dir(s) ({CliStyle.BadgeOk(CliStyle.FormatBytes(cleared.BytesFreed), styled)} freed)");
                if (cleared.SkippedSymlinks > 0)
                    Console.WriteLine($"  Symlinks: {CliStyle.BadgeWarn($"{cleared.SkippedSymlinks} skipped", styled)}");
                if (cleared.LockedEntries > 0)
                    Console.WriteLine($"  Locked  : {CliStyle.BadgeWarn($"{cleared.LockedEntries} skipped", styled)}");
                return 0;
            }

            if (showPath && !pr.GetValue(sizeOpt))
            {
                var root = Path.GetFullPath(SecureCache.Root);
                if (jsonMode)
                    CliHost.WriteJson(new CliCachePathOutput(root, Directory.Exists(root)), CliHost.JsonContext.CliCachePathOutput);
                else
                    Console.WriteLine(root);
                return 0;
            }

            var report = CacheManager.Inspect();
            if (jsonMode)
            {
                CliHost.WriteJson(report, CliHost.JsonContext.CacheReport);
                return 0;
            }

            Console.WriteLine(CliStyle.Header("Il2CppStudio Cache", styled));
            Console.WriteLine($"  Root  : {report.Root}");
            if (!report.Exists)
            {
                Console.WriteLine($"  State : {CliStyle.Muted("empty (not yet created)", styled)}");
                return 0;
            }
            Console.WriteLine($"  Total : {report.TotalFiles:N0} file(s), {CliStyle.Accent(CliStyle.FormatBytes(report.TotalBytes), styled)}");
            if (report.Buckets.Count > 0)
            {
                Console.WriteLine();
                var rows = report.Buckets
                    .Select(b => new[]
                    {
                        b.Name,
                        b.IsSymlink ? "-" : b.Files.ToString("N0"),
                        b.IsSymlink ? "symlink (skipped)" : CliStyle.FormatBytes(b.Bytes),
                    })
                    .ToList();
                Console.WriteLine(CliStyle.FormatTable(["Bucket", "Files", "Size"], rows, styled));
            }
            return 0;
        });
        return cmd;
    }
}
