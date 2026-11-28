#!/usr/bin/env python3
"""Summarise the night history (TASK-201): which jobs got slower, changed answers or stopped working.

    bench/history_summary.py [--dir DIR] [--last N] [--ratio R] [--min-delta S] [--all] [--tool T]

Reads DIR/history.tsv (default $NIGHTLY_DIR or ~/.local/state/pellet-nightly), one row per job per run,
and prints one line per tool and job with the wall times of its last N ok runs (as a sparkline and the
numbers), the last run against the median of the earlier ones, and flags:
  SLOWER    the last ok wall is over R times (default 1.25) the median of the earlier ones and over S
            seconds (default 5) more, the same test as night.py's `slower`
  FASTER    the mirror image
  CHANGED   the answer checksum differs from the previous ok run's
  FAILING   the last run is not ok (timeout, error) though an earlier one was
Only flagged jobs are listed unless --all. Exit status 1 if anything is SLOWER, CHANGED or FAILING, so a
cron job can mail it. Runs of the same job under another operand order are separate jobs (`ID [asc]`).
"""
import argparse, os, statistics, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import night  # noqa: E402  (HEADER, read_history)

BARS = "▁▂▃▄▅▆▇█"


def sparkline(values):
    lo, hi = min(values), max(values)
    return "".join(BARS[0 if hi == lo else round((v - lo) / (hi - lo) * (len(BARS) - 1))] for v in values)


def summarise(rows, last=8, ratio=1.25, min_delta=5.0, tool=None):
    """One dict per (tool, job) with at least one ok run: key, walls (last N ok), status, flags."""
    series = {}
    for r in rows:
        if r["status"] in ("skipped", "skipped-busy") or (tool and r["tool"] != tool):
            continue
        series.setdefault((r["tool"], r["job"]), []).append(r)
    out = []
    for key, runs in sorted(series.items()):
        ok = [r for r in runs if r["status"] == "ok"]
        if not ok:
            continue
        walls = [float(r["wall_s"]) for r in ok]
        now, before, flags = walls[-1], walls[:-1], []
        if runs[-1]["status"] != "ok":
            flags.append("FAILING")
        if before and runs[-1]["status"] == "ok":
            med = statistics.median(before[-last:])
            if now > ratio * med and now - med > min_delta:
                flags.append("SLOWER")
            elif now < med / ratio and med - now > min_delta:
                flags.append("FASTER")
        sums = [r["checksum"] for r in ok if r["checksum"] != "-"]
        if len(sums) >= 2 and sums[-1] != sums[-2] and runs[-1]["status"] == "ok":
            flags.append("CHANGED")
        out.append(dict(key=key, walls=walls[-last:], runs=len(runs), status=runs[-1]["status"],
                        date=runs[-1]["date"], rev=runs[-1]["rev"], flags=flags))
    return out


def format_line(s):
    tool, job = s["key"]
    nums = " ".join(f"{w:.1f}" for w in s["walls"])
    return (f"{' '.join(s['flags']) or '-':16} {tool:10} {job:18} {sparkline(s['walls']):9} {nums}  "
            f"[{s['runs']} runs, last {s['date']} {s['rev']} {s['status']}]")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dir", default=os.environ.get("NIGHTLY_DIR", os.path.expanduser("~/.local/state/pellet-nightly")))
    ap.add_argument("--last", type=int, default=8)
    ap.add_argument("--ratio", type=float, default=1.25)
    ap.add_argument("--min-delta", type=float, default=5.0)
    ap.add_argument("--tool")
    ap.add_argument("--all", action="store_true", help="list jobs without a flag too")
    args = ap.parse_args()
    rows = night.read_history(os.path.join(args.dir, "history.tsv"))
    if not rows:
        print(f"no history in {args.dir}")
        return 0
    summary = summarise(rows, args.last, args.ratio, args.min_delta, args.tool)
    shown = [s for s in summary if args.all or s["flags"]]
    print("\n".join(map(format_line, shown)) or f"no flagged jobs among {len(summary)}")
    return 1 if any(f in ("SLOWER", "CHANGED", "FAILING") for s in summary for f in s["flags"]) else 0


if __name__ == "__main__":
    sys.exit(main())
