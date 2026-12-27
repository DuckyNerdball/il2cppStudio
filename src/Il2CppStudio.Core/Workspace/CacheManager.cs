namespace Il2CppStudio.Core.Workspace;

/// <summary>Size summary for a single top-level directory or file group under <see cref="SecureCache.Root"/>.</summary>
public sealed record CacheBucketInfo(string Name, string Path, int Files, long Bytes, bool IsSymlink);

/// <summary>Read-only inventory of <see cref="SecureCache.Root"/>.</summary>
public sealed record CacheReport(
    string Root,
    bool Exists,
    long TotalBytes,
    int TotalFiles,
    IReadOnlyList<CacheBucketInfo> Buckets);

/// <summary>Summary returned by <see cref="CacheManager.Clear"/>.</summary>
public sealed record CacheClearResult(
    string Root,
    int FilesRemoved,
    int DirectoriesRemoved,
    long BytesFreed,
    int SkippedSymlinks,
    int LockedEntries);

/// <summary>
/// Safe, symlink-refusing inspection and cleanup strictly confined to <see cref="SecureCache.Root"/>.
/// Every directory and file operation verifies both <see cref="SafePath.IsUnderRoot"/> and
/// <see cref="SecureCache.IsSymlink"/> before descending or deleting.
/// </summary>
public static class CacheManager
{
    public static CacheReport Inspect(string? root = null)
    {
        var fullRoot = Path.GetFullPath(string.IsNullOrWhiteSpace(root) ? SecureCache.Root : root);
        if (!Directory.Exists(fullRoot))
            return new CacheReport(fullRoot, Exists: false, 0, 0, []);
        if (SecureCache.IsSymlink(fullRoot))
            return new CacheReport(fullRoot, Exists: true, 0, 0,
                [new CacheBucketInfo("(root)", fullRoot, 0, 0, IsSymlink: true)]);

        var buckets = new List<CacheBucketInfo>();
        long totalBytes = 0;
        var totalFiles = 0;

        foreach (var dir in Directory.EnumerateDirectories(fullRoot).OrderBy(static d => Path.GetFileName(d), StringComparer.OrdinalIgnoreCase))
        {
            var name = Path.GetFileName(dir);
            if (!SafePath.IsUnderRoot(fullRoot, dir))
                continue;
            if (SecureCache.IsSymlink(dir))
            {
                buckets.Add(new CacheBucketInfo(name, dir, 0, 0, IsSymlink: true));
                continue;
            }
            var (files, bytes) = MeasureDirectory(fullRoot, dir);
            totalFiles += files;
            totalBytes += bytes;
            buckets.Add(new CacheBucketInfo(name, dir, files, bytes, IsSymlink: false));
        }

        var rootFiles = 0;
        long rootBytes = 0;
        foreach (var file in Directory.EnumerateFiles(fullRoot))
        {
            if (!SafePath.IsUnderRoot(fullRoot, file) || SecureCache.IsSymlink(file))
                continue;
            try
            {
                rootBytes += new FileInfo(file).Length;
                rootFiles++;
            }
            catch
            {
                // Ignore files deleted concurrently while inspecting.
            }
        }
        if (rootFiles > 0)
        {
            totalFiles += rootFiles;
            totalBytes += rootBytes;
            buckets.Add(new CacheBucketInfo("(root-files)", fullRoot, rootFiles, rootBytes, IsSymlink: false));
        }

        return new CacheReport(fullRoot, Exists: true, totalBytes, totalFiles, buckets);
    }

    public static CacheClearResult Clear(string? root = null)
    {
        var fullRoot = Path.GetFullPath(string.IsNullOrWhiteSpace(root) ? SecureCache.Root : root);
        if (!Directory.Exists(fullRoot))
            return new CacheClearResult(fullRoot, 0, 0, 0, 0, 0);
        if (SecureCache.IsSymlink(fullRoot))
            return new CacheClearResult(fullRoot, 0, 0, 0, SkippedSymlinks: 1, LockedEntries: 0);

        var filesRemoved = 0;
        var dirsRemoved = 0;
        long bytesFreed = 0;
        var skippedSymlinks = 0;
        var lockedEntries = 0;

        ClearDirectoryContents(fullRoot, fullRoot, ref filesRemoved, ref dirsRemoved, ref bytesFreed, ref skippedSymlinks, ref lockedEntries);
        return new CacheClearResult(fullRoot, filesRemoved, dirsRemoved, bytesFreed, skippedSymlinks, lockedEntries);
    }

    private static (int Files, long Bytes) MeasureDirectory(string root, string dir)
    {
        var files = 0;
        long bytes = 0;
        var stack = new Stack<string>();
        stack.Push(dir);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (!SafePath.IsUnderRoot(root, current) || SecureCache.IsSymlink(current))
                continue;

            try
            {
                foreach (var file in Directory.EnumerateFiles(current))
                {
                    if (!SafePath.IsUnderRoot(root, file) || SecureCache.IsSymlink(file))
                        continue;
                    try
                    {
                        bytes += new FileInfo(file).Length;
                        files++;
                    }
                    catch { /* concurrent delete */ }
                }
                foreach (var sub in Directory.EnumerateDirectories(current))
                {
                    if (SafePath.IsUnderRoot(root, sub) && !SecureCache.IsSymlink(sub))
                        stack.Push(sub);
                }
            }
            catch { /* unreadable subdirectory */ }
        }
        return (files, bytes);
    }

    private static void ClearDirectoryContents(
        string root,
        string dir,
        ref int filesRemoved,
        ref int dirsRemoved,
        ref long bytesFreed,
        ref int skippedSymlinks,
        ref int lockedEntries)
    {
        if (!SafePath.IsUnderRoot(root, dir) && !string.Equals(Path.GetFullPath(dir), root, StringComparison.OrdinalIgnoreCase))
            return;

        string[] files;
        string[] subdirs;
        try
        {
            files = Directory.GetFiles(dir);
            subdirs = Directory.GetDirectories(dir);
        }
        catch
        {
            lockedEntries++;
            return;
        }

        foreach (var file in files)
        {
            if (!SafePath.IsUnderRoot(root, file))
                continue;
            if (SecureCache.IsSymlink(file))
            {
                skippedSymlinks++;
                continue;
            }
            long len = 0;
            try { len = new FileInfo(file).Length; } catch { }
            try
            {
                File.Delete(file);
                filesRemoved++;
                bytesFreed += len;
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
            {
                lockedEntries++;
            }
        }

        foreach (var sub in subdirs)
        {
            if (!SafePath.IsUnderRoot(root, sub))
                continue;
            if (SecureCache.IsSymlink(sub))
            {
                skippedSymlinks++;
                continue;
            }
            ClearDirectoryContents(root, sub, ref filesRemoved, ref dirsRemoved, ref bytesFreed, ref skippedSymlinks, ref lockedEntries);
            try
            {
                Directory.Delete(sub, recursive: false);
                dirsRemoved++;
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
            {
                lockedEntries++;
            }
        }
    }
}
