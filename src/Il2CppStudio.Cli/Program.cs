using System.CommandLine;
using Il2CppStudio.Cli;
using Il2CppStudio.Cli.Commands;
using Il2CppStudio.Cli.Daemon;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core;

// Il2CppStudio CLI. Every GUI operation maps to a verb here and runs through the same Core services
// (Il2CppWorkspace + WorkspaceSetup), so CLI and GUI produce identical results.

// A typo'd IL2CPPSTUDIO_* switch changes nothing; say so once, names only.
EnvSwitches.WarnUnknownOnce();

if (args.Length > 0 && args.Contains("--mcp", StringComparer.Ordinal))
    return McpServer.RunStdio();

// Transparently reuse the local warm-workspace daemon for read-only verbs when running.
if (args.Length > 0
    && DaemonProtocol.SupportedCommands.Contains(args[0])
    && !EnvSwitches.IsOn(EnvSwitches.NoDaemon)
    && !args.Any(static a => a is "--no-daemon" or "--help" or "-h" or "-?"))
{
    var verboseFlag = args.Any(static a => a is "--verbose" or "-v");
    var jsonFlag = args.Contains("--json", StringComparer.OrdinalIgnoreCase);
    var req = new DaemonRequest(
        Command: args[0],
        Args: args,
        WorkingDirectory: Environment.CurrentDirectory,
        Verbose: verboseFlag,
        Json: jsonFlag,
        Styled: CliStyle.IsEnabled(jsonFlag),
        NoCache: EnvSwitches.IsOn(EnvSwitches.NoCache),
        CacheRoot: EnvSwitches.GetValue(EnvSwitches.CacheRoot),
        Switches: EnvSwitches.All
            .Select(sw => (sw.Name, Value: EnvSwitches.GetValue(sw.Name)))
            .Where(x => x.Value is not null)
            .ToDictionary(x => x.Name, x => x.Value!));
    if (DaemonClient.TrySend(req) is { } daemonResp)
    {
        if (daemonResp.Stdout.Length > 0) Console.Out.Write(daemonResp.Stdout);
        if (daemonResp.Stderr.Length > 0) Console.Error.Write(daemonResp.Stderr);
        return daemonResp.ExitCode;
    }
}

RootCommand BuildRoot(Func<string[], int> commandInvoker)
{
    var verbose = new Option<bool>("--verbose", "-v") { Description = "Show debug/verbose diagnostics on the console.", Recursive = true };
    var json = new Option<bool>("--json") { Description = "Write machine-readable JSON to stdout.", Recursive = true };
    var noDaemon = new Option<bool>("--no-daemon") { Description = "Bypass any running background daemon and execute in-process.", Recursive = true };
    var mcpOption = new Option<bool>("--mcp") { Description = "Run the built-in stdio MCP server (JSON-RPC 2.0)." };

    var root = new RootCommand("Il2CppStudio — Unity IL2CPP build inspection, verification and decompilation suite");
    root.Options.Add(verbose);
    root.Options.Add(json);
    root.Options.Add(noDaemon);
    root.Options.Add(mcpOption);

    var mcpCmd = new Command("mcp", "Run the built-in stdio MCP server (JSON-RPC 2.0).");
    mcpCmd.SetAction(_ => McpServer.RunStdio());
    root.Subcommands.Add(mcpCmd);

    root.Subcommands.Add(DaemonCommands.Daemon(json, commandInvoker));
    root.Subcommands.Add(CacheCommands.Cache(json));
    root.Subcommands.Add(SwitchCommands.Switches(json));
    root.Subcommands.Add(CodeCommands.Load(verbose, json));
    root.Subcommands.Add(CodeCommands.Inspect(verbose, json));
    root.Subcommands.Add(CodeCommands.Census(verbose, json));
    root.Subcommands.Add(CodeCommands.CensusGateCommand(verbose, json));
    root.Subcommands.Add(CodeCommands.DllCensus(verbose, json));
    root.Subcommands.Add(XrefCommands.Xrefs(verbose, json));
    root.Subcommands.Add(XrefCommands.ExportScripts(verbose, json));
    root.Subcommands.Add(ToolCommands.Extract(verbose, json));
    root.Subcommands.Add(ToolCommands.EnableDebug(verbose, json));
    root.Subcommands.Add(ToolCommands.TestAccuracy(verbose, json));
    root.Subcommands.Add(ToolCommands.OpenHex(verbose, json));
    root.Subcommands.Add(InfoCommands.Metadata(verbose, json));
    root.Subcommands.Add(InfoCommands.Pe(verbose, json));
    root.Subcommands.Add(InfoCommands.Disasm(verbose, json));
    root.Subcommands.Add(InfoCommands.Helpers(verbose, json));
    root.Subcommands.Add(ExportCommands.Validate(verbose, json));
    root.Subcommands.Add(ExportCommands.Decls(verbose, json));
    root.Subcommands.Add(ExportCommands.Interop(verbose, json));
    root.Subcommands.Add(ExportCommands.DiffSplit(verbose, json));
    root.Subcommands.Add(ExportCommands.EvidenceCardsCommand(verbose, json));
    root.Subcommands.Add(ExportCommands.Formats(verbose, json));
    root.Subcommands.Add(ExportCommands.Processors(verbose, json));
    root.Subcommands.Add(ExportCommands.Apply(verbose, json));
    root.Subcommands.Add(SignatureCommands.Info(verbose, json));
    root.Subcommands.Add(SignatureCommands.Decompile(verbose, json));
    root.Subcommands.Add(SignatureCommands.GenerateSignatures(verbose, json));
    root.Subcommands.Add(SignatureCommands.UseSignatures(verbose, json));
    return root;
}

int InvokeInProcess(string[] invokeArgs) => BuildRoot(InvokeInProcess).Parse(invokeArgs).Invoke();

return InvokeInProcess(args);
