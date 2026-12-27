using System.Globalization;
using System.Text;

namespace Il2CppStudio.Cli;

/// <summary>
/// Zero-dependency TTY-aware ANSI styling for human-readable CLI output.
/// Automatically degrades to plain text when redirected, in <c>--json</c> mode,
/// when <c>NO_COLOR</c> or <c>CI</c> is set, or when <c>TERM=dumb</c>.
/// </summary>
internal static class CliStyle
{
    private const string Reset = "\x1b[0m";
    private const string Bold = "\x1b[1m";
    private const string Dim = "\x1b[2m";
    private const string Green = "\x1b[32m";
    private const string Yellow = "\x1b[33m";
    private const string Red = "\x1b[31m";
    private const string Cyan = "\x1b[36m";

    [ThreadStatic] private static bool? t_ambientStyled;

    public static IDisposable Override(bool styled)
    {
        var previous = t_ambientStyled;
        t_ambientStyled = styled;
        return new Scope(previous);
    }

    private sealed class Scope(bool? previous) : IDisposable
    {
        public void Dispose() => t_ambientStyled = previous;
    }

    public static bool IsEnabled(bool jsonMode = false)
    {
        if (jsonMode) return false;
        if (t_ambientStyled is { } over) return over;
        return IsEnabled(
            isOutputRedirected: Console.IsOutputRedirected,
            jsonMode: false,
            noColor: Environment.GetEnvironmentVariable("NO_COLOR"),
            ci: Environment.GetEnvironmentVariable("CI"),
            term: Environment.GetEnvironmentVariable("TERM"));
    }

    internal static bool IsEnabled(
        bool isOutputRedirected,
        bool jsonMode,
        string? noColor,
        string? ci,
        string? term) =>
        !isOutputRedirected
        && !jsonMode
        && string.IsNullOrEmpty(noColor)
        && string.IsNullOrEmpty(ci)
        && !string.Equals(term, "dumb", StringComparison.OrdinalIgnoreCase);

    public static string Header(string text, bool styled) =>
        styled ? $"{Bold}{Cyan}{text}{Reset}" : text;

    public static string Muted(string text, bool styled) =>
        styled ? $"{Dim}{text}{Reset}" : text;

    public static string Accent(string text, bool styled) =>
        styled ? $"{Cyan}{text}{Reset}" : text;

    public static string BadgeOk(string text, bool styled) =>
        styled ? $"{Bold}{Green}{text}{Reset}" : text;

    public static string BadgeWarn(string text, bool styled) =>
        styled ? $"{Bold}{Yellow}{text}{Reset}" : text;

    public static string BadgeError(string text, bool styled) =>
        styled ? $"{Bold}{Red}{text}{Reset}" : text;

    public static string FormatBytes(long bytes) => bytes switch
    {
        < 1024 => string.Create(CultureInfo.InvariantCulture, $"{bytes} B"),
        < 1024 * 1024 => string.Create(CultureInfo.InvariantCulture, $"{bytes / 1024.0:F1} KB"),
        < 1024L * 1024 * 1024 => string.Create(CultureInfo.InvariantCulture, $"{bytes / (1024.0 * 1024.0):F2} MB"),
        _ => string.Create(CultureInfo.InvariantCulture, $"{bytes / (1024.0 * 1024.0 * 1024.0):F2} GB"),
    };

    public static string FormatTable(string[] headers, IReadOnlyList<string[]> rows, bool styled)
    {
        var widths = new int[headers.Length];
        for (var i = 0; i < headers.Length; i++)
            widths[i] = headers[i].Length;
        foreach (var row in rows)
        {
            for (var i = 0; i < Math.Min(row.Length, widths.Length); i++)
            {
                if (row[i].Length > widths[i])
                    widths[i] = row[i].Length;
            }
        }

        var sb = new StringBuilder();
        for (var i = 0; i < headers.Length; i++)
        {
            if (i > 0) sb.Append("  ");
            var cell = i == headers.Length - 1 ? headers[i] : headers[i].PadRight(widths[i]);
            sb.Append(styled ? $"{Bold}{cell}{Reset}" : cell);
        }
        sb.AppendLine();

        for (var i = 0; i < headers.Length; i++)
        {
            if (i > 0) sb.Append("  ");
            var sep = new string('-', widths[i]);
            sb.Append(Muted(sep, styled));
        }
        sb.AppendLine();

        foreach (var row in rows)
        {
            for (var i = 0; i < headers.Length; i++)
            {
                if (i > 0) sb.Append("  ");
                var val = i < row.Length ? row[i] : "";
                sb.Append(i == headers.Length - 1 ? val : val.PadRight(widths[i]));
            }
            sb.AppendLine();
        }
        return sb.ToString().TrimEnd();
    }
}
