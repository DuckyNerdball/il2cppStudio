using System.Security.Cryptography;
using System.Text;
using System.Text.Json.Serialization;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Daemon;

internal sealed record DaemonRequest(
    string Command,
    string[] Args,
    string WorkingDirectory,
    bool Verbose,
    bool Json,
    bool Styled,
    bool NoCache,
    string? CacheRoot,
    // Registered IL2CPPSTUDIO_* switches present in the client environment.
    // The daemon applies exactly these for the request (restoring its own
    // environment afterwards), so a warm workspace is never reused under
    // different switch semantics than the client asked for. Null from older
    // clients means: inherit the daemon environment unchanged.
    Dictionary<string, string>? Switches = null);

internal sealed record DaemonResponse(
    int ExitCode,
    string Stdout,
    string Stderr,
    bool WorkspaceCacheHit = false,
    string? LoadedTarget = null,
    long UptimeSeconds = 0,
    long IdleRemainingSeconds = 0,
    int RequestsServed = 0,
    int Pid = 0,
    string? Endpoint = null);

internal sealed record DaemonStateFile(
    int Pid,
    string Endpoint,
    DateTime StartedUtc,
    int IdleTimeoutSeconds);

[JsonSourceGenerationOptions(WriteIndented = false, DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull)]
[JsonSerializable(typeof(DaemonRequest))]
[JsonSerializable(typeof(DaemonResponse))]
[JsonSerializable(typeof(DaemonStateFile))]
internal sealed partial class DaemonJsonContext : JsonSerializerContext;

internal static class DaemonProtocol
{
    public const string PingCommand = "__ping";
    public const string StatusCommand = "__status";
    public const string StopCommand = "__stop";
    public const int DefaultIdleSeconds = 600;
    public const int MaxMessageBytes = 64 * 1024 * 1024;
    // Stay safely under 90 bytes and well below macOS's 104-byte sun_path limit.
    internal const int MaxUnixSocketPathBytes = 88;

    public static readonly HashSet<string> SupportedCommands = new(StringComparer.OrdinalIgnoreCase)
    {
        "info", "inspect", "xrefs", "disasm", "helpers", "decls", "dump",
    };

    public static string DaemonDirectory(string? cacheRoot = null) =>
        Path.Combine(Path.GetFullPath(string.IsNullOrWhiteSpace(cacheRoot) ? SecureCache.Root : cacheRoot), "daemon");

    public static string StateFilePath(string? cacheRoot = null) =>
        Path.Combine(DaemonDirectory(cacheRoot), "daemon.json");

    private static string ComputeEndpointHash(string root, string userName)
    {
        var seed = Encoding.UTF8.GetBytes($"{root}|{userName}");
        return Convert.ToHexString(SHA256.HashData(seed)).ToLowerInvariant();
    }

    internal static string ResolveUnixSocketPath(string cacheRoot, string? userName = null)
    {
        var defaultPath = $"{cacheRoot.TrimEnd('/', '\\')}/daemon/daemon.sock";
        if (Encoding.UTF8.GetByteCount(defaultPath) <= MaxUnixSocketPathBytes)
            return defaultPath;
        var hash = ComputeEndpointHash(cacheRoot, userName ?? Environment.UserName);
        return $"/tmp/il2cpp-{hash[..16]}/d.sock";
    }

    public static string EndpointName(string? cacheRoot = null)
    {
        var root = Path.GetFullPath(string.IsNullOrWhiteSpace(cacheRoot) ? SecureCache.Root : cacheRoot);
        if (OperatingSystem.IsWindows())
            return $"il2cppstudio-daemon-{ComputeEndpointHash(root, Environment.UserName)[..16]}";
        return ResolveUnixSocketPath(root, Environment.UserName);
    }

    public static async Task WriteLineJsonAsync(Stream stream, string json, CancellationToken ct)
    {
        var payload = Encoding.UTF8.GetBytes(json + "\n");
        await stream.WriteAsync(payload, ct).ConfigureAwait(false);
        await stream.FlushAsync(ct).ConfigureAwait(false);
    }

    public static async Task<string?> ReadLineBoundedNoCloseAsync(Stream stream, int maxBytes, CancellationToken ct)
    {
        var ms = new MemoryStream(Math.Min(4096, maxBytes));
        var chunk = new byte[4096];
        var total = 0;
        while (true)
        {
            var n = await stream.ReadAsync(chunk, ct).ConfigureAwait(false);
            if (n == 0)
                return ms.Length == 0 ? null : Encoding.UTF8.GetString(ms.GetBuffer(), 0, (int)ms.Length);
            var nl = Array.IndexOf(chunk, (byte)'\n', 0, n);
            if (nl >= 0)
            {
                if (total + nl > maxBytes)
                    throw new InvalidDataException($"Daemon IPC message exceeded {maxBytes:N0} byte limit.");
                ms.Write(chunk, 0, nl);
                return Encoding.UTF8.GetString(ms.GetBuffer(), 0, (int)ms.Length).TrimEnd('\r');
            }
            total += n;
            if (total > maxBytes)
                throw new InvalidDataException($"Daemon IPC message exceeded {maxBytes:N0} byte limit.");
            ms.Write(chunk, 0, n);
        }
    }
}
