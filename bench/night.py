#!/usr/bin/env python3
"""Reusable night runner (TASK-187): budgets, deadline, memory caps, history, report, queue.

    bench/night.py run [--profile nightly|overnight] [options]
    bench/night.py enqueue ID [key=value ...] [# note]    # ask the next night run for a one-off job
    bench/night.py queue                                   # show the pending queue

Profiles (what to run; the machinery is shared):
  nightly    the queue first, then the large-ontology bench set (GO, EFO, GALEN, NCIT, TCO, FTC) for
             each tool in --tools, via bench/run_bench.py's command lines.
  overnight  TASK-77: stage 1 (W3C conformance test), roundtrip (tests/roundtrip.rs: write and re-read
             every corpus ontology in ofn/owx/rdf, compare axioms and classification), stage 2 (BioPortal test).

Every job runs alone, under `systemd-run --user --scope -p MemoryMax=NG -p MemorySwapMax=0`, with a
timeout of min(job timeout, what is left of its stage budget, what is left of the global deadline).
The run first checks free memory and load and exits 0 ("busy") if the machine is in use, and takes
a lock so two runs never overlap. Outputs go under --dir (default ~/.local/state/pellet-nightly):
  reports/<stamp>-<profile>.md   the dated report
  history.tsv                    one row per job per run (wall, peak RSS, checksum, change flags)
  runs/<stamp>-<profile>/        stdout/stderr per job (PELLET_PROF=1 phase timers are in *.err)
  queue.txt, queue-done.tsv      one-off requests (see docs/nightly.md)
Exit status: 0 done (or machine busy), 1 a checksum changed or a stage job failed, 2 usage/setup.
"""
import argparse, datetime, fcntl, hashlib, os, shlex, signal, socket, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_bench as rb  # noqa: E402  (command lines, manifests, data location)

ROOT = rb.ROOT
HEADER = ["date", "profile", "rev", "stage", "job", "tool", "status", "wall_s", "user_s",
          "max_rss_mb", "checksum", "change", "note"]
BENCH_IDS = ["bench/GO", "bench/EFO", "bench/GALEN", "bench/NCIT", "corpus/FTC", "corpus/TCO"]
BIG_MEM_GB = {"bench/GO": 10}  # Standing instruction 7: 10G for GO, 6G otherwise
DEFAULT_MEM_GB = 6


class Job:
    def __init__(self, name, tool, stage, argv, env=None, mem_gb=DEFAULT_MEM_GB, timeout=900,
                 hash_stdout=False, note="", cwd=ROOT, skip=None):
        self.name, self.tool, self.stage, self.argv = name, tool, stage, argv
        self.env, self.mem_gb, self.timeout = env or {}, mem_gb, timeout
        self.hash_stdout, self.note, self.cwd, self.skip = hash_stdout, note, cwd, skip


# ---------------------------------------------------------------- machine state

def mem_available_gb():
    for line in open("/proc/meminfo"):
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) / 1048576
    return 0.0


def busy_reason(min_free_gb, max_load):
    """Why the machine is too busy to start, or None."""
    free, load = mem_available_gb(), os.getloadavg()[0]
    if free < min_free_gb:
        return f"only {free:.1f} GB memory available (need {min_free_gb})"
    if load > max_load:
        return f"load average {load:.2f} (limit {max_load})"
    return None


def wait_for_backup(minutes):
    """horned-owl's nightly job waits for the backup script: it competes for disk and CPU."""
    end = time.time() + minutes * 60
    while subprocess.run(["pgrep", "-f", os.path.expanduser("~/bin/local/backup")],
                         capture_output=True).returncode == 0 and time.time() < end:
        time.sleep(30)


def git_rev():
    r = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
    return r.stdout.strip() or "-"


# ---------------------------------------------------------------- queue

def parse_queue_line(line):
    """`ID [key=value ...] [# note]` -> (id, options, note), or None for blank/comment lines.
    Keys: tool, timeout (s), mem (GB), prof (0/1), extra (CLI args, quote them)."""
    body, _, note = line.partition("#")
    toks = shlex.split(body)
    if not toks:
        return None
    opts = dict(t.split("=", 1) for t in toks[1:] if "=" in t)
    return toks[0], opts, note.strip()


def read_queue(path):
    try:
        return [l.rstrip("\n") for l in open(path) if parse_queue_line(l)]
    except OSError:
        return []


# ---------------------------------------------------------------- job construction

def manifest_entries():
    import json
    entries = {}
    for manifest, _ in rb.SETS.values():
        for e in json.load(open(os.path.join(ROOT, manifest)))["entries"]:
            entries[e["id"]] = e
    return entries


def bench_job(entries, with_imports, entry_id, tool, stage, timeout, mem_gb=None, extra=(), prof=True, note=""):
    """A classify job for one manifest id, built from run_bench's command lines."""
    e = entries.get(entry_id)
    if e is None:
        return Job(entry_id, tool, stage, [], skip=f"no manifest entry {entry_id}", note=note)
    path = os.path.join(rb.DATA, e["path"])
    name = entry_id.split("/", 1)[1]
    skip = None
    if not os.path.exists(rb.BINS[tool]):
        skip = f"no binary {rb.BINS[tool]}"
    elif not os.path.exists(path):
        skip = f"no data {path}"
    elif tool == "hermit-rs" and not (path := rb.hermit_input(path, name)):
        skip = "no ofn/owx input for hermit-rs"
    argv = rb.command(tool, path, timeout)
    env = {}
    if tool == "pellet-rs":
        argv += list(extra)
        env["PELLET_PROF"] = "1" if prof else ""
        if name in with_imports:
            argv += ["--catalog", os.path.join(rb.DATA, "imports/catalog.xml")]
    mem = mem_gb or BIG_MEM_GB.get(entry_id, DEFAULT_MEM_GB)
    return Job(entry_id, tool, stage, argv, env, mem, timeout, hash_stdout=tool == "pellet-rs",
               note=note, skip=skip)


def queue_jobs(args, entries, with_imports):
    jobs = []
    for line in read_queue(args.queue):
        entry_id, opts, note = parse_queue_line(line)
        job = bench_job(entries, with_imports, entry_id, opts.get("tool", "pellet-rs"), "queue",
                        int(opts.get("timeout", args.job_timeout)),
                        int(opts["mem"]) if "mem" in opts else None,
                        shlex.split(opts.get("extra", "")), opts.get("prof", "1") != "0", note or "queued")
        job.queue_line = line
        jobs.append(job)
    return jobs


def nightly_stages(args, entries, with_imports):
    ids = args.ids or BENCH_IDS
    jobs = [bench_job(entries, with_imports, i, t, "bench", args.job_timeout, args.mem, prof=not args.no_prof)
            for t in args.tools for i in ids]
    return [("queue", args.budgets.get("queue", 60), queue_jobs(args, entries, with_imports)),
            ("bench", args.budgets.get("bench", 240), jobs)]


def overnight_stages(args, entries, with_imports):
    def cargo(test, env):
        return ["cargo", "test", "--release", "--test", test, "--", "--nocapture"], env
    w3c, w3c_env = cargo("w3c", {"W3C_TIMEOUT_SECS": str(args.w3c_timeout)})
    bio, bio_env = cargo("bioportal", {"BIOPORTAL_FULL": "1",
                                       "BIOPORTAL_TIMEOUT_SECS": str(args.bioportal_timeout),
                                       "BIOPORTAL_REPORT_DIR": os.path.join(args.rundir, "bioportal")})
    rt, rt_env = cargo("roundtrip", {"ROUNDTRIP_FULL": "1",
                                     "ROUNDTRIP_CLASSIFY_SECS": str(args.roundtrip_timeout),
                                     "ROUNDTRIP_REPORT_DIR": os.path.join(args.rundir, "roundtrip")})
    rt_cmd = args.roundtrip_cmd or os.environ.get("NIGHTLY_ROUNDTRIP_CMD", "")
    if rt_cmd:  # an override replaces tests/roundtrip.rs
        rt, rt_env = ["bash", "-c", rt_cmd], {}
    big = 86400  # the stage budget is the limit
    return [("w3c", args.budgets.get("w3c", 60), [Job("w3c", "cargo", "w3c", w3c, w3c_env, 8, big)]),
            ("roundtrip", args.budgets.get("roundtrip", 60), [Job("roundtrip", "cargo", "roundtrip", rt, rt_env, 8, big)]),
            ("bioportal", args.budgets.get("bioportal", 240), [Job("bioportal", "cargo", "bioportal", bio, bio_env, 10, big)])]


PROFILES = {"nightly": nightly_stages, "overnight": overnight_stages}


# ---------------------------------------------------------------- running a job

def checksum_lines(path):
    """sha256 of the sorted lines (class hierarchy output has no stable order)."""
    with open(path, "rb") as f:
        return hashlib.sha256(b"".join(sorted(f))).hexdigest()[:16]


def run_job(job, timeout, rundir, systemd=True):
    """Run `job` capped and timed out; returns a result dict."""
    safe = f"{job.stage}-{job.tool}-{job.name}".replace("/", "_")
    out_path, err_path = os.path.join(rundir, safe + ".out"), os.path.join(rundir, safe + ".err")
    # /usr/bin/time reports the child's peak RSS; wait4 on our own fork would include the python
    # parent's size at fork time.
    rss_path = os.path.join(rundir, safe + ".rss")
    argv = ["/usr/bin/time", "-f", "%M", "-o", rss_path] + job.argv if os.path.exists("/usr/bin/time") else job.argv
    if systemd:
        argv = ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={job.mem_gb}G",
                "-p", "MemorySwapMax=0", "--"] + argv
    env = {**os.environ, **{k: v for k, v in job.env.items() if v}}
    if "PELLET_PROF" in job.env and not job.env["PELLET_PROF"]:
        env.pop("PELLET_PROF", None)
    t0, killed = time.time(), False
    with open(out_path, "w") as fo, open(err_path, "w") as fe:
        p = subprocess.Popen(argv, stdout=fo, stderr=fe, cwd=job.cwd, env=env, start_new_session=True)
        while True:
            pid, st, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.time() - t0 > timeout and not killed:
                killed = True
                os.killpg(p.pid, signal.SIGTERM)
                kill_at = time.time() + 10
            if killed and time.time() > kill_at:
                os.killpg(p.pid, signal.SIGKILL)
            time.sleep(0.05)
    wall = time.time() - t0
    rc = -9 if killed else os.waitstatus_to_exitcode(st)
    status = "ok" if rc == 0 else "timeout" if killed or rc == 4 else f"error({rc})"
    if status.startswith("error") and rc in (-9, 137):
        status = "killed(oom?)"
    checksum = "-"
    if status == "ok" and job.hash_stdout:
        checksum = checksum_lines(out_path)
    if job.hash_stdout:
        os.remove(out_path)  # classification output of a big ontology is large
        out_path = None
    try:
        rss_mb = int(open(rss_path).read().split()[-1]) / 1024
    except (OSError, ValueError, IndexError):
        rss_mb = ru.ru_maxrss / 1024
    return dict(status=status, wall=wall, user=ru.ru_utime, rss=rss_mb, checksum=checksum,
                out=out_path, err=err_path)


# ---------------------------------------------------------------- history and report

def read_history(path):
    try:
        with open(path) as f:
            rows = [dict(zip(HEADER, l.rstrip("\n").split("\t"))) for l in f][1:]
        return rows
    except OSError:
        return []


def compare(history, job_key, res):
    """Change flags against the last ok run of the same job: checksum, then wall time."""
    prev = [r for r in history if (r["tool"], r["job"]) == job_key and r["status"] == "ok"]
    if res["status"] != "ok" or not prev:
        return "new" if not prev and res["status"] == "ok" else "-"
    last, flags = prev[-1], []
    if res["checksum"] != "-" and last["checksum"] != "-":
        flags.append("same" if res["checksum"] == last["checksum"] else "CHANGED")
    old = float(last["wall_s"])
    if res["wall"] > 1.25 * old and res["wall"] - old > 5:
        flags.append("slower")
    elif res["wall"] < 0.8 * old and old - res["wall"] > 5:
        flags.append("faster")
    return ",".join(flags) or "-"


def append_history(path, rows):
    new = not os.path.exists(path)
    with open(path, "a") as f:
        if new:
            f.write("\t".join(HEADER) + "\n")
        for r in rows:
            f.write("\t".join(str(r[h]) for h in HEADER) + "\n")


SUMMARY_MARKERS = ("test result", "conformance [", "bioportal stage 2", "agree ", "consistency checked",
                   "total wall-clock", "roundtrip: ", "per syntax differing", "regressions", "roundtrip problems",
                   "Fail\t", "UnexpectedPass\t", "DISAGREE", "FAILED")


def tail_summary(paths, n=12):
    """The summary lines of a cargo test stage: libtest's `test result:` and the runners' own summaries
    (printed to stderr with --nocapture, so every path is searched), else the last lines."""
    lines = []
    for path in paths:
        try:
            lines += [l.rstrip() for l in open(path, errors="replace") if l.strip()]
        except OSError:
            pass
    key = [l for l in lines if l.lstrip().startswith(SUMMARY_MARKERS)]
    return (key or lines)[-n:]


def write_report(path, meta, stages, rows, log):
    out = [f"# Night run {meta['stamp']} ({meta['profile']})", "",
           f"- rev {meta['rev']} on {meta['host']}; global deadline {meta['deadline_min']} min; "
           f"used {meta['used_min']:.1f} min",
           f"- start: {meta['start_state']}", f"- caps: {meta['caps']}", f"- run files: `{meta['rundir']}`", ""]
    out += ["## Stages", "", "| stage | budget min | used min | jobs run | notes |", "|---|---|---|---|---|"]
    for name, budget, used, ran, note in stages:
        out.append(f"| {name} | {budget} | {used / 60:.1f} | {ran} | {note} |")
    out += ["", "## Jobs", "", "| stage | job | tool | status | wall s | user s | peak RSS MB | checksum | change | note |",
            "|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        out.append(f"| {r['stage']} | {r['job']} | {r['tool']} | {r['status']} | {r['wall_s']} | {r['user_s']} | "
                   f"{r['max_rss_mb']} | {r['checksum']} | {r['change']} | {r['note']} |")
    flagged = [r for r in rows if any(f in r["change"] for f in ("CHANGED", "slower"))]
    out += ["", "## Changes since the last run", ""]
    out += [f"- **{r['change']}**: {r['tool']} {r['job']}" for r in flagged] or ["- none"]
    out += ["", "## Output of stage jobs", ""]
    for line in log:
        out.append(line)
    open(path, "w").write("\n".join(out) + "\n")


# ---------------------------------------------------------------- run

def execute(args):
    stamp = datetime.datetime.now().strftime("%Y-%m-%d_%H%M%S")
    os.makedirs(os.path.join(args.dir, "reports"), exist_ok=True)
    os.makedirs(os.path.join(args.dir, "runs"), exist_ok=True)
    lock = open(os.path.join(args.dir, "lock"), "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        print("another night run holds the lock: exiting")
        return 0
    args.rundir = os.path.join(args.dir, "runs", f"{stamp}-{args.profile}")
    entries, with_imports = manifest_entries(), rb.imports_names()
    stages = PROFILES[args.profile](args, entries, with_imports)

    if args.dry_run:
        for name, budget, jobs in stages:
            print(f"stage {name}: budget {budget} min")
            for j in jobs:
                print(f"  {j.tool} {j.name} mem {j.mem_gb}G timeout {j.timeout}s"
                      f"{' SKIP: ' + j.skip if j.skip else ''}\n    {shlex.join(j.argv)}")
        return 0

    if args.wait_backup:
        wait_for_backup(args.wait_backup)
    reason = busy_reason(args.min_free_gb, args.max_load)
    if reason:
        print(f"machine busy ({reason}): exiting without running")
        append_history(os.path.join(args.dir, "history.tsv"), [dict(
            zip(HEADER, [stamp, args.profile, git_rev(), "-", "-", "-", "skipped-busy", 0, 0, 0, "-", "-", reason]))])
        return 0
    if subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"]).returncode != 0:
        print("systemd-run --user --scope does not work here", file=sys.stderr)
        return 2
    os.makedirs(args.rundir, exist_ok=True)

    history_path = os.path.join(args.dir, "history.tsv")
    history, rev = read_history(history_path), git_rev()
    t_start = time.time()
    deadline = t_start + args.deadline_min * 60
    rows, stage_rows, log, done_lines, bad = [], [], [], [], False
    meta = dict(stamp=stamp, profile=args.profile, rev=rev, host=socket.gethostname(),
                deadline_min=args.deadline_min, rundir=args.rundir,
                start_state=f"{mem_available_gb():.1f} GB available, load {os.getloadavg()[0]:.2f}",
                caps="MemoryMax per job (6G, GO 10G, stage tests 8-10G), MemorySwapMax=0")
    for name, budget, jobs in stages:
        stage_end = min(time.time() + budget * 60, deadline)
        used0, ran, note = time.time(), 0, ""
        for job in jobs:
            row = dict(date=stamp, profile=args.profile, rev=rev, stage=name, job=job.name, tool=job.tool,
                       note=job.note)
            remaining = min(stage_end, deadline) - time.time()
            if job.skip or remaining < args.min_job_s:
                why = job.skip or ("global deadline" if time.time() >= deadline - args.min_job_s else "stage budget")
                row.update(status="skipped", wall_s=0, user_s=0, max_rss_mb=0, checksum="-", change="-",
                           note=f"{job.note} {why}".strip())
                note = note or ("budget exhausted" if not job.skip else "")
            else:
                print(f"[{name}] {job.tool} {job.name} (timeout {min(job.timeout, remaining):.0f}s)", flush=True)
                res = run_job(job, min(job.timeout, remaining), args.rundir)
                ran += 1
                row.update(status=res["status"], wall_s=f"{res['wall']:.2f}", user_s=f"{res['user']:.2f}",
                           max_rss_mb=f"{res['rss']:.0f}", checksum=res["checksum"],
                           change=compare(history, (job.tool, job.name), res))
                row["note"] = f"{job.note} {os.path.relpath(res['err'], args.dir)}".strip()
                if "CHANGED" in row["change"] or (job.tool in ("cargo", "shell") and res["status"] != "ok"):
                    bad = True
                if job.tool in ("cargo", "shell"):
                    log += [f"### {name} ({res['status']}, {res['wall'] / 60:.1f} min)", "```"] \
                        + tail_summary([res["out"], res["err"]]) + ["```", ""]
                if getattr(job, "queue_line", None):
                    done_lines.append((job.queue_line, row))
            rows.append(row)
        stage_rows.append((name, budget, time.time() - used0, ran, note))
    append_history(history_path, rows)
    if done_lines and args.queue_consume:
        with open(os.path.join(args.dir, "queue-done.tsv"), "a") as f:
            for line, row in done_lines:
                f.write("\t".join([stamp, line, row["status"], str(row["wall_s"]), str(row["max_rss_mb"]),
                                   row["change"], f"{stamp}-{args.profile}.md"]) + "\n")
        ran_lines = {l for l, r in done_lines if r["status"] != "skipped"}
        keep = [l for l in open(args.queue).read().splitlines() if l not in ran_lines]
        open(args.queue, "w").write("".join(l + "\n" for l in keep))
    meta["used_min"] = (time.time() - t_start) / 60
    report = os.path.join(args.dir, "reports", f"{stamp}-{args.profile}.md")
    write_report(report, meta, stage_rows, rows, log)
    print(f"report: {report}")
    return 1 if bad else 0


def parse_budgets(text):
    return {k: float(v) for k, v in (p.split("=") for p in text.split(",") if p)}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    state = os.environ.get("NIGHTLY_DIR", os.path.expanduser("~/.local/state/pellet-nightly"))
    for name in ("run", "enqueue", "queue"):
        p = sub.add_parser(name)
        p.add_argument("--dir", default=state, help="state directory (env NIGHTLY_DIR)")
        if name == "enqueue":
            p.add_argument("request", nargs="+", help="ID [key=value ...] [# note]")
    r = sub.choices["run"]
    r.add_argument("--profile", choices=PROFILES, default="nightly")
    r.add_argument("--deadline-min", type=float, default=None, help="global deadline (default 300 nightly, 360 overnight)")
    r.add_argument("--budget", default="", help="stage budgets in minutes, e.g. bench=120,queue=30 or w3c=60,roundtrip=60,bioportal=240")
    r.add_argument("--tools", default="pellet-rs", help="comma list of pellet-rs,hermit-rs,rustdl")
    r.add_argument("--ids", nargs="*", help="manifest ids instead of the default large set (e.g. corpus/FAO)")
    r.add_argument("--job-timeout", type=int, default=900, help="per bench job, seconds")
    r.add_argument("--mem", type=int, default=None, help="MemoryMax GB for every bench job")
    r.add_argument("--no-prof", action="store_true", help="do not set PELLET_PROF=1")
    r.add_argument("--min-free-gb", type=float, default=16)
    r.add_argument("--max-load", type=float, default=max(2.0, (os.cpu_count() or 4) / 4))
    r.add_argument("--wait-backup", type=float, default=0, help="minutes to wait for ~/bin/local/backup")
    r.add_argument("--min-job-s", type=float, default=30, help="do not start a job with less time left")
    r.add_argument("--roundtrip-cmd", default="", help="replace the roundtrip stage's command (default: tests/roundtrip.rs)")
    r.add_argument("--roundtrip-timeout", type=int, default=60, help="per classification in the roundtrip stage, seconds")
    r.add_argument("--w3c-timeout", type=int, default=10)
    r.add_argument("--bioportal-timeout", type=int, default=60)
    r.add_argument("--queue", default=None)
    r.add_argument("--no-queue-consume", dest="queue_consume", action="store_false")
    r.add_argument("--dry-run", action="store_true", help="print the plan and exit")
    args = ap.parse_args()
    os.makedirs(args.dir, exist_ok=True)
    queue = os.path.join(args.dir, "queue.txt")
    if args.cmd == "enqueue":
        line = " ".join(args.request)
        parse_queue_line(line) or sys.exit("empty request")
        with open(queue, "a") as f:
            f.write(line + "\n")
        print(f"queued in {queue}: {line}")
        return 0
    if args.cmd == "queue":
        print("\n".join(read_queue(queue)) or "(empty)")
        return 0
    args.queue = args.queue or queue
    args.tools = [t for t in args.tools.split(",") if t]
    if any(t not in rb.BINS for t in args.tools):
        sys.exit(f"unknown tool in {args.tools}")
    args.budgets = parse_budgets(args.budget)
    if args.deadline_min is None:
        args.deadline_min = 360 if args.profile == "overnight" else 300
    return execute(args)


if __name__ == "__main__":
    sys.exit(main())
