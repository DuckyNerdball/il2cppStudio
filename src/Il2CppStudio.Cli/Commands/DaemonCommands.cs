using System.CommandLine;
using Il2CppStudio.Cli.Daemon;
using Il2CppStudio.Core;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// <c>daemon start|stop|status</c>: manage the local warm-workspace background daemon.
/// </summary>
internal static class DaemonCommands
{
    public static Command Daemon(Option<bool> json, Func<string[], int> commandInvoker)
    {
        var cmd = new Command("daemon", "Manage the local background daemon that keeps the active workspace warm in RAM.");

        var foreground = new Option<bool>("--foreground") { Description = "Run the daemon server in the foreground until stopped or idle timeout expires." };
        var idleSeconds = new Option<int>("--idle-seconds")
        {
            Description = $"Idle auto-shutdown timeout in seconds (default {DaemonProtocol.DefaultIdleSeconds}, or IL2CPPSTUDIO_DAEMON_IDLE_SECONDS).",
            DefaultValueFactory = _ => EnvSwitches.GetInt(EnvSwitches.DaemonIdleSeconds, DaemonProtocol.DefaultIdleSeconds, requirePositive: true),
        };
        var startCmd = new Command("start", "Start the local background daemon.") { foreground, idleSeconds };
        startCmd.SetAction(pr =>
        {
            var jsonMode = pr.GetValue(json);
            var styled = CliStyle.IsEnabled(jsonMode);
            var idle = Math.Max(1, pr.GetValue(idleSeconds));
            if (pr.GetValue(foreground))
            {
                using var server = new DaemonServer(commandInvoker, idle);
                using var cts = new CancellationTokenSource();
                Console.CancelKeyPress += (_, e) => { e.Cancel = true; cts.Cancel(); };
                server.RunAsync(cts.Token).GetAwaiter().GetResult();
                return 0;
            }
            if (DaemonClient.StartBackground(idle, out var status) && status is not null)
            {
                if (jsonMode)
                    CliHost.WriteJson(status, DaemonJsonContext.Default.DaemonResponse);
                else
                    Console.WriteLine($"{CliStyle.BadgeOk("daemon running", styled)} (pid {status.Pid}, endpoint {status.Endpoint}, idle timeout {idle}s)");
                return 0;
            }
            Console.Error.WriteLine(CliStyle.BadgeError("failed to start daemon", styled));
            return 1;
        });

        var stopCmd = new Command("stop", "Stop the running background daemon.");
        stopCmd.SetAction(pr =>
        {
            var jsonMode = pr.GetValue(json);
            var styled = CliStyle.IsEnabled(jsonMode);
            var stopped = DaemonClient.Stop();
            if (jsonMode)
                CliHost.WriteJson(new DaemonResponse(0, stopped ? "stopped" : "not-running", ""), DaemonJsonContext.Default.DaemonResponse);
            else if (stopped)
                Console.WriteLine(CliStyle.BadgeOk("daemon stopped", styled));
            else
                Console.WriteLine(CliStyle.Muted("daemon is not running", styled));
            return 0;
        });

        var statusCmd = new Command("status", "Show background daemon status and warm workspace details.");
        statusCmd.SetAction(pr =>
        {
            var jsonMode = pr.GetValue(json);
            var styled = CliStyle.IsEnabled(jsonMode);
            var status = DaemonClient.Status();
            if (status is null)
            {
                if (jsonMode)
                    CliHost.WriteJson(new DaemonResponse(1, "stopped", ""), DaemonJsonContext.Default.DaemonResponse);
                else
                    Console.WriteLine(CliStyle.Muted("daemon: stopped", styled));
                return 0;
            }
            if (jsonMode)
            {
                CliHost.WriteJson(status, DaemonJsonContext.Default.DaemonResponse);
                return 0;
            }
            Console.WriteLine(CliStyle.Header("Il2CppStudio Daemon", styled));
            Console.WriteLine($"  Status    : {CliStyle.BadgeOk("running", styled)} (pid {status.Pid})");
            Console.WriteLine($"  Endpoint  : {status.Endpoint}");
            Console.WriteLine($"  Uptime    : {status.UptimeSeconds}s  (idle shutdown in {status.IdleRemainingSeconds}s)");
            Console.WriteLine($"  Requests  : {status.RequestsServed:N0}");
            Console.WriteLine($"  Workspace : {status.LoadedTarget ?? "(none loaded)"}");
            return 0;
        });

        cmd.Subcommands.Add(startCmd);
        cmd.Subcommands.Add(stopCmd);
        cmd.Subcommands.Add(statusCmd);
        return cmd;
    }
}
