using System.Diagnostics;
using System.IO.Pipes;
using System.Net.Sockets;
using System.Text;
using System.Text.Json;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Daemon;

/// <summary>
/// Single-user local background daemon that keeps the most recently loaded
/// <see cref="Il2CppWorkspace"/> warm in RAM (invalidating immediately when
/// input file content hashes or load options change) so repeated read-only CLI
/// invocations (<c>info</c>, <c>inspect</c>, <c>xrefs</c>, <c>disasm</c>,
/// <c>helpers</c>, <c>decls</c>) skip metadata/binary loading and registration.
/// </summary>
internal sealed class DaemonServer : IDisposable
{
    private sealed record WorkspaceKey(
        string NormalizedPath,
        bool SubstituteBcl,
        bool UseBuildBackup,
        string? MetadataXorKey,
        string? SignaturesPath,
        bool SignaturesClosest,
        string ContentHash);

    private readonly string? _cacheRoot;
    private readonly string _endpoint;
    private readonly string _daemonDir;
    private readonly string _statePath;
    private readonly int _idleTimeoutSeconds;
    private readonly Func<string[], int> _commandInvoker;
    private readonly Stopwatch _uptime = Stopwatch.StartNew();
    private readonly DateTime _startedUtc = DateTime.UtcNow;
    private readonly SemaphoreSlim _execGate = new(1, 1);
    private readonly CancellationTokenSource _shutdownCts = new();
    private long _lastActivityTicks = Stopwatch.GetTimestamp();
    private int _requestsServed;
    private WorkspaceKey? _warmKey;
    private Il2CppWorkspace? _warmWorkspace;
    private bool _disposed;

    public string Endpoint => _endpoint;

    public DaemonServer(
        Func<string[], int> commandInvoker,
        int idleTimeoutSeconds = DaemonProtocol.DefaultIdleSeconds,
        string? cacheRoot = null)
    {
        _commandInvoker = commandInvoker;
        _idleTimeoutSeconds = Math.Max(1, idleTimeoutSeconds);
        _cacheRoot = cacheRoot;
        _daemonDir = DaemonProtocol.DaemonDirectory(cacheRoot);
        _statePath = DaemonProtocol.StateFilePath(cacheRoot);
        _endpoint = DaemonProtocol.EndpointName(cacheRoot);
    }

    public async Task RunAsync(CancellationToken externalCt = default)
    {
        using var linked = CancellationTokenSource.CreateLinkedTokenSource(externalCt, _shutdownCts.Token);
        var ct = linked.Token;

        SecureCache.CreatePrivateDirectory(_daemonDir);
        WriteStateFile();

        Socket? unixListener = null;
        try
        {
            if (!OperatingSystem.IsWindows())
            {
                var socketDir = Path.GetDirectoryName(_endpoint);
                if (!string.IsNullOrWhiteSpace(socketDir))
                {
                    if (Directory.Exists(socketDir) && SecureCache.IsSymlink(socketDir))
                        throw new IOException($"Refusing to use symlinked socket directory '{socketDir}'.");
                    Directory.CreateDirectory(socketDir, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
                    SecureCache.CreatePrivateDirectory(socketDir);
                    if (SecureCache.IsSymlink(socketDir))
                        throw new IOException($"Refusing to use symlinked socket directory '{socketDir}'.");
                }
                if (File.Exists(_endpoint))
                {
                    if (SecureCache.IsSymlink(_endpoint))
                        throw new IOException($"Refusing to replace symlinked socket path '{_endpoint}'.");
                    File.Delete(_endpoint);
                }
                unixListener = new Socket(AddressFamily.Unix, SocketType.Stream, ProtocolType.Unspecified);
                unixListener.Bind(new UnixDomainSocketEndPoint(_endpoint));
                SecureCache.RestrictFile(_endpoint);
                unixListener.Listen(8);
            }

            _ = Task.Run(() => IdleWatchdogAsync(linked), CancellationToken.None);

            while (!ct.IsCancellationRequested)
            {
                Stream? stream = null;
                try
                {
                    if (OperatingSystem.IsWindows())
                    {
                        var pipe = new NamedPipeServerStream(
                            _endpoint,
                            PipeDirection.InOut,
                            NamedPipeServerStream.MaxAllowedServerInstances,
                            PipeTransmissionMode.Byte,
                            PipeOptions.Asynchronous | PipeOptions.CurrentUserOnly);
                        await pipe.WaitForConnectionAsync(ct).ConfigureAwait(false);
                        stream = pipe;
                    }
                    else
                    {
                        var client = await unixListener!.AcceptAsync(ct).ConfigureAwait(false);
                        stream = new NetworkStream(client, ownsSocket: true);
                    }
                }
                catch (OperationCanceledException)
                {
                    break;
                }
                catch
                {
                    if (ct.IsCancellationRequested) break;
                    continue;
                }

                using (stream)
                {
                    await HandleConnectionAsync(stream, ct).ConfigureAwait(false);
                }
            }
        }
        finally
        {
            unixListener?.Dispose();
            CleanupFiles();
            DisposeWarmWorkspace();
        }
    }

    public void RequestStop() => _shutdownCts.Cancel();

    private async Task IdleWatchdogAsync(CancellationTokenSource cts)
    {
        try
        {
            while (!cts.IsCancellationRequested)
            {
                await Task.Delay(TimeSpan.FromSeconds(Math.Min(5, Math.Max(1, _idleTimeoutSeconds / 2))), cts.Token).ConfigureAwait(false);
                var idle = Stopwatch.GetElapsedTime(Interlocked.Read(ref _lastActivityTicks));
                if (idle.TotalSeconds >= _idleTimeoutSeconds)
                {
                    cts.Cancel();
                    break;
                }
            }
        }
        catch (OperationCanceledException) { }
    }

    private void TouchActivity() => Interlocked.Exchange(ref _lastActivityTicks, Stopwatch.GetTimestamp());

    private long IdleRemainingSeconds()
    {
        var idle = Stopwatch.GetElapsedTime(Interlocked.Read(ref _lastActivityTicks)).TotalSeconds;
        return Math.Max(0, (long)(_idleTimeoutSeconds - idle));
    }

    private DaemonResponse BuildStatusResponse(int exitCode = 0, string message = "") => new(
        ExitCode: exitCode,
        Stdout: message,
        Stderr: "",
        WorkspaceCacheHit: false,
        LoadedTarget: _warmKey?.NormalizedPath,
        UptimeSeconds: (long)_uptime.Elapsed.TotalSeconds,
        IdleRemainingSeconds: IdleRemainingSeconds(),
        RequestsServed: Volatile.Read(ref _requestsServed),
        Pid: Environment.ProcessId,
        Endpoint: _endpoint);

    private async Task HandleConnectionAsync(Stream stream, CancellationToken ct)
    {
        DaemonResponse response;
        var shouldStop = false;
        try
        {
            var line = await DaemonProtocol.ReadLineBoundedNoCloseAsync(stream, DaemonProtocol.MaxMessageBytes, ct).ConfigureAwait(false);
            if (string.IsNullOrWhiteSpace(line))
                return;
            var req = JsonSerializer.Deserialize(line, DaemonJsonContext.Default.DaemonRequest);
            if (req is null)
            {
                response = new DaemonResponse(2, "", "Invalid daemon request payload.");
            }
            else if (req.Command == DaemonProtocol.PingCommand)
            {
                response = BuildStatusResponse(0, "pong");
            }
            else if (req.Command == DaemonProtocol.StatusCommand)
            {
                response = BuildStatusResponse(0, "running");
            }
            else if (req.Command == DaemonProtocol.StopCommand)
            {
                response = BuildStatusResponse(0, "stopping");
                shouldStop = true;
            }
            else if (!DaemonProtocol.SupportedCommands.Contains(req.Command))
            {
                response = new DaemonResponse(2, "", $"Command '{req.Command}' is not supported by the daemon.");
            }
            else
            {
                TouchActivity();
                response = await ExecuteCommandAsync(req, ct).ConfigureAwait(false);
                Interlocked.Increment(ref _requestsServed);
                TouchActivity();
            }
        }
        catch (Exception ex)
        {
            response = new DaemonResponse(1, "", $"daemon error: {ex.Message}\n");
        }

        try
        {
            var json = JsonSerializer.Serialize(response, DaemonJsonContext.Default.DaemonResponse);
            await DaemonProtocol.WriteLineJsonAsync(stream, json, CancellationToken.None).ConfigureAwait(false);
        }
        catch
        {
            // Client disconnected before reading response.
        }

        if (shouldStop)
            _shutdownCts.Cancel();
    }

    private async Task<DaemonResponse> ExecuteCommandAsync(DaemonRequest req, CancellationToken ct)
    {
        await _execGate.WaitAsync(ct).ConfigureAwait(false);
        try
        {
            var cacheHit = false;
            var targetPath = ResolveTargetPath(req.Args, req.WorkingDirectory);
            var origOut = Console.Out;
            var origErr = Console.Error;
            var origCwd = Environment.CurrentDirectory;
            using var outWriter = new StringWriter(new StringBuilder(4096));
            using var errWriter = new StringWriter(new StringBuilder(1024));
            try
            {
                if (!string.IsNullOrWhiteSpace(req.WorkingDirectory) && Directory.Exists(req.WorkingDirectory))
                    Environment.CurrentDirectory = req.WorkingDirectory;
                Console.SetOut(outWriter);
                Console.SetError(errWriter);

                using var styleScope = CliStyle.Override(req.Styled);
                using var warmScope = CliHost.EnterWarmWorkspaceProvider(
                    (loadPath, loadOptions, sink) => GetOrLoadWorkspace(loadPath, loadOptions, sink, out cacheHit));

                // Avoid mutating global environment; pass --no-daemon so invoked parser never recurses.
                var invokeArgs = req.Args.Contains("--no-daemon", StringComparer.OrdinalIgnoreCase)
                    ? req.Args
                    : [.. req.Args, "--no-daemon"];
                var exitCode = _commandInvoker(invokeArgs);

                outWriter.Flush();
                errWriter.Flush();
                return new DaemonResponse(
                    ExitCode: exitCode,
                    Stdout: outWriter.ToString(),
                    Stderr: errWriter.ToString(),
                    WorkspaceCacheHit: cacheHit,
                    LoadedTarget: _warmKey?.NormalizedPath ?? targetPath,
                    UptimeSeconds: (long)_uptime.Elapsed.TotalSeconds,
                    IdleRemainingSeconds: IdleRemainingSeconds(),
                    RequestsServed: Volatile.Read(ref _requestsServed) + 1,
                    Pid: Environment.ProcessId,
                    Endpoint: _endpoint);
            }
            finally
            {
                Console.SetOut(origOut);
                Console.SetError(origErr);
                try { Environment.CurrentDirectory = origCwd; } catch { }
            }
        }
        finally
        {
            _execGate.Release();
        }
    }

    private Il2CppWorkspace GetOrLoadWorkspace(
        string path,
        WorkspaceOptions options,
        IDiagnosticSink sink,
        out bool cacheHit)
    {
        var fullPath = Path.GetFullPath(path);
        var hash = ComputeTargetContentHash(fullPath);
        var key = new WorkspaceKey(
            NormalizedPath: fullPath,
            SubstituteBcl: options.SubstituteBcl,
            UseBuildBackup: options.UseBuildBackup,
            MetadataXorKey: options.MetadataXorKey,
            SignaturesPath: options.HelperSignatures is null ? null : "sig-supplied",
            SignaturesClosest: options.HelperSignaturesClosestFallback,
            ContentHash: hash);

        if (_warmWorkspace is not null
            && _warmKey == key
            && !options.IsMemoryDump
            && options.ImageBaseOverride is null
            && options.CodeRegistrationVa is null
            && options.MetadataRegistrationVa is null)
        {
            cacheHit = true;
            return _warmWorkspace;
        }

        cacheHit = false;
        DisposeWarmWorkspace();
        var ws = Il2CppWorkspace.Load(fullPath, sink, options);
        if (!options.IsMemoryDump
            && options.ImageBaseOverride is null
            && options.CodeRegistrationVa is null
            && options.MetadataRegistrationVa is null
            && hash.Length > 0)
        {
            ws.KeepAliveForDaemon = true;
            _warmWorkspace = ws;
            _warmKey = key;
        }
        return ws;
    }

    private static string ComputeTargetContentHash(string fullPath)
    {
        try
        {
            if (File.Exists(fullPath))
                return SecureCache.ContentKey([fullPath], "daemon-file-v1");
            if (!Directory.Exists(fullPath))
                return "";
            var files = GameFolderLocator.Locate(fullPath, NullDiagnosticSink.Instance);
            try
            {
                var inputs = new List<string>(2);
                if (files.BinaryPath is { } bin && File.Exists(bin)) inputs.Add(bin);
                if (files.MetadataPath is { } meta && File.Exists(meta)) inputs.Add(meta);
                if (files.LegacyAsmJsPath is { } asmJs && File.Exists(asmJs)) inputs.Add(asmJs);
                if (inputs.Count == 0 && Directory.EnumerateFiles(fullPath, "*.data", SearchOption.AllDirectories).FirstOrDefault() is { } dataFile)
                    inputs.Add(dataFile);
                if (inputs.Count == 0) return "";
                return SecureCache.ContentKey(inputs, "daemon-dir-v1");
            }
            finally
            {
                files.Archive?.Dispose();
            }
        }
        catch
        {
            return "";
        }
    }

    private static string? ResolveTargetPath(string[] args, string cwd)
    {
        if (args.Length < 2) return null;
        for (var i = 1; i < args.Length; i++)
        {
            if (!args[i].StartsWith('-'))
            {
                var candidate = args[i];
                if (!Path.IsPathRooted(candidate) && !string.IsNullOrWhiteSpace(cwd))
                    candidate = Path.Combine(cwd, candidate);
                return Path.GetFullPath(candidate);
            }
        }
        return null;
    }

    private void WriteStateFile()
    {
        try
        {
            var tmp = _statePath + "." + Guid.NewGuid().ToString("N") + ".tmp";
            var json = JsonSerializer.Serialize(
                new DaemonStateFile(Environment.ProcessId, _endpoint, _startedUtc, _idleTimeoutSeconds),
                DaemonJsonContext.Default.DaemonStateFile);
            File.WriteAllText(tmp, json, new UTF8Encoding(false));
            SecureCache.RestrictFile(tmp);
            SecureCache.AtomicReplaceFile(tmp, _statePath);
        }
        catch { /* best-effort metadata file */ }
    }

    private void CleanupFiles()
    {
        try { if (File.Exists(_statePath) && !SecureCache.IsSymlink(_statePath)) File.Delete(_statePath); } catch { }
        if (!OperatingSystem.IsWindows())
        {
            try { if (File.Exists(_endpoint) && !SecureCache.IsSymlink(_endpoint)) File.Delete(_endpoint); } catch { }
            var socketDir = Path.GetDirectoryName(_endpoint);
            if (!string.IsNullOrWhiteSpace(socketDir)
                && !string.Equals(Path.GetFullPath(socketDir), Path.GetFullPath(_daemonDir), StringComparison.Ordinal)
                && Directory.Exists(socketDir)
                && !SecureCache.IsSymlink(socketDir))
            {
                try { Directory.Delete(socketDir, recursive: false); } catch { }
            }
        }
    }

    private void DisposeWarmWorkspace()
    {
        _warmWorkspace?.DisposeOwned();
        _warmWorkspace = null;
        _warmKey = null;
    }

    public void Dispose()
    {
        if (_disposed) return;
        _disposed = true;
        _shutdownCts.Cancel();
        DisposeWarmWorkspace();
        _shutdownCts.Dispose();
        _execGate.Dispose();
    }
}
