#!/usr/bin/env python3
"""Reusable night runner (TASK-187): budgets, deadline, memory caps, history, report, queue.

    bench/night.py run [--profile nightly|overnight] [options]
    bench/night.py enqueue ID [key=value ...] [# note]    # ask the next night run for a one-off job
    bench/night.py queue                                   # show the pending queue

Profiles (what to run; the machinery is shared):
  nightly    the queue first, then the large-ontology bench set (GO, EFO, GALEN, NCIT, TCO, FTC) for
             each tool in --tools (default pellet-rs, whelk-rs, elk), via bench/run_bench.py's command
             lines; then `compare`: GO, EFO, GALEN, NCIT classified by pellet-rs and whelk-rs and compared
             with ELK (conformance/diff_reasoners.py --reference elk; Pellet gives no gold standard).
  overnight  TASK-77/202: conformance (tests/conformance.rs: EL corpus, wg, whelk), stage 1 (W3C test),
             roundtrip (tests/roundtrip.rs: write and re-read every corpus ontology in ofn/owx/rdf, compare
             axioms; classify the original and the written copies and compare, within a classification budget),
             stage 2 (BioPortal test), then the queue (TASK-268); optionally --w3c-extra (null-status and
             EXTRACREDIT W3C cases, not a gate), --random and --with-big (the nightly profile's large
             ontologies, then `chain-dr`: the BioPortal ontologies over 8 MB with role chains and
             domains/ranges, TASK-237).
             Result counts are compared with BASELINES and with the previous run, and regressions flagged.

Every job runs alone, under `systemd-run --user --scope -p MemoryMax=NG -p MemorySwapMax=0`, with a
timeout of min(job timeout, what is left of its stage budget, what is left of the global deadline). What
a stage leaves of its budget is added to the next one's.
The run first checks free memory and load and exits 0 ("busy") if the machine is in use, and takes
a lock so two runs never overlap; only then (with --build) does it build, capped like everything else. Outputs go under --dir (default ~/.local/state/pellet-nightly):
  reports/<stamp>-<profile>.md   the dated report
  history.tsv                    one row per job per run (wall, peak RSS, checksum, change flags)
  runs/<stamp>-<profile>/        stdout/stderr per job (PELLET_PROF=1 phase timers are in *.err)
  queue.txt, queue-done.tsv      one-off requests (see docs/nightly.md)
Exit status: 0 done (or machine busy), 1 a checksum changed or a stage job failed, 2 usage/setup.
"""
import argparse, collections, datetime, fcntl, hashlib, json, os, re, shlex, shutil, signal, socket, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_bench as rb  # noqa: E402  (command lines, manifests, data location)
dr = rb.dr  # conformance/diff_reasoners.py

ROOT = rb.ROOT
HEADER = ["date", "profile", "rev", "stage", "job", "tool", "status", "wall_s", "user_s",
          "max_rss_mb", "checksum", "change", "note"]
BENCH_IDS = ["bench/GO", "bench/EFO", "bench/GALEN", "bench/NCIT", "corpus/FTC", "corpus/TCO"]
JAVA = "pellet-java"  # Java Pellet in docker (gold-standard/time_pellet.sh): a timing column, no gold standard needed
JAVA_SCRIPT = os.path.join(ROOT, "gold-standard/time_pellet.sh")
# The pseudo-tool that compares answers on the ontologies Pellet gives no gold standard for (TASK-204).
COMPARE = "compare"
COMPARE_SCRIPT = os.path.join(ROOT, "conformance/diff_reasoners.py")
COMPARE_IDS = BENCH_IDS[:4]
COMPARE_REFERENCE, COMPARE_REASONERS = "elk", "pellet-rs,whelk"
COMPARE_MEM_GB = 10  # the reasoners run in turn, but the reference answer stays in python beside them
COMPARE_LIMIT = 100  # difference lines kept per reasoner: enough for all of GO's expected extras
# TASK-237: the ontologies of bench/select_chain_dr.py, classified with and without chain_implied.
CHAIN_DR_FILE = os.path.join(ROOT, "bench/chain_dr.json")
CHAIN_DR_CONVERT_MEM_GB = 10  # robot on a document of over 100 MB
# Entries that cannot give a measurement (TASK-277): not tried unless --chain-dr-ids names them.
ZIPPED = "the download is a zip, which robot cannot read"
CHAIN_DR_UNUSABLE = {
    "BIOMODELS": ZIPPED,
    "OCDARWNE": ZIPPED,
    "OCDARWN": ZIPPED,
    "INBANCIDO": "imports a semanticweb.org ontology that cannot be fetched",
    "DINTO": "imports ontology-metadata-slim.owl, which is gone from GitHub",
    "ONTOPSYCARE": 'the input has an ill-formed language tag (xml:lang="r"), which horned-owl rejects',
}
NO_IMPLIED = "-no-implied"  # not " [..]": the answers may differ, so this is no order of the same job
IMPLIED_LINE = re.compile(r"^chain-implied axioms: (\d+)", re.M)
DEADLINE_MIN = {"nightly": 300, "overnight": 360}
BUILD_RESERVE_MIN = 15  # --build runs inside the deadline
# Default stage budgets in minutes: what each stage is sure of. What it leaves unused is added to the next
# stage's. Each profile's sum, with every option, leaves BUILD_RESERVE_MIN of its deadline, so no stage is
# cut unless the build or a --budget takes more (TASK-268, TASK-283; docs/nightly.md has the measurements).
BUDGETS = {
    "nightly": {"queue": 60, "bench": 180, "compare": 45},
    "overnight": {"conformance": 10, "w3c": 5, "roundtrip": 15, "bioportal": 10, "queue": 60,
                  "w3c-extra": 25, "random": 20, "bench": 65, "compare": 45, "chain-dr": 90},
}
BIG_MEM_GB = {"bench/GO": 10}  # Standing instruction 7: 10G for GO, 6G otherwise
DEFAULT_MEM_GB = 6
QUEUE_KEYS = ("tool", "timeout", "mem", "prof", "extra")


class Job:
    def __init__(self, name, tool, stage, argv, env=None, mem_gb=DEFAULT_MEM_GB, timeout=900,
                 hash_stdout=False, note="", cwd=ROOT, skip=None, gate=True, discard_stdout=False, convert=None,
                 min_s=0, skip_when=None, metrics=None):
        self.name, self.tool, self.stage, self.argv = name, tool, stage, argv
        self.env, self.mem_gb, self.timeout = env or {}, mem_gb, timeout
        self.hash_stdout, self.note, self.cwd, self.skip = hash_stdout, note, cwd, skip
        self.gate = gate  # False: a failure is reported but does not make the run exit 1
        self.discard_stdout = discard_stdout or hash_stdout  # classification output of a big ontology is large
        self.convert = convert  # (source, target): a ROBOT conversion the job needs that is not there yet
        self.min_s = min_s  # not started with less than this left (default --min-job-s)
        self.skip_when = skip_when  # () -> a reason not to run, asked when the job's turn comes
        self.metrics = metrics  # the key prefix of its result counts, if not its stage's name
        self.result = None  # run_job's, once run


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


def build(args):
    """Build the release binary and the test binaries, capped, after the busy check (so a run never
    trips on its own compile load) and inside the global deadline. False if a build failed."""
    for argv in (["cargo", "build", "--release", "--bin", "pellet-rs"], ["cargo", "test", "--release", "--no-run"]):
        print("[build]", shlex.join(argv), flush=True)
        argv = ["timeout", str(args.build_timeout), "systemd-run", "--user", "--scope", "--quiet",
                "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0", "--"] + argv
        if subprocess.run(argv, cwd=ROOT).returncode != 0:
            print("build failed or timed out: exiting", file=sys.stderr)
            return False
    return True


def git_rev():
    r = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
    return r.stdout.strip() or "-"


# ---------------------------------------------------------------- queue

def parse_queue_line(line):
    """`ID [key=value ...] [# note]` -> (id, options, note), or None for blank/comment lines.
    Keys: tool, timeout (s), mem (GB), prof (0/1), extra (CLI args, quote them).
    ValueError for a line no run could use."""
    body, _, note = line.partition("#")
    toks = shlex.split(body)
    if not toks:
        return None
    opts = {}
    for tok in toks[1:]:
        key, eq, value = tok.partition("=")
        if not eq or key not in QUEUE_KEYS:
            raise ValueError(f"unknown option {tok!r} (keys: {', '.join(QUEUE_KEYS)})")
        opts[key] = value
    for key in ("timeout", "mem"):
        if key in opts and not opts[key].isdigit():
            raise ValueError(f"{key} is not a whole number: {opts[key]!r}")
    if opts.get("tool", "pellet-rs") not in (*rb.BINS, JAVA, COMPARE):
        raise ValueError(f"unknown tool {opts['tool']!r}")
    shlex.split(opts.get("extra", ""))
    return toks[0], opts, note.strip()


def queue_line(request):
    """The queue line for `enqueue`'s arguments, requoting an option value the shell unquoted."""
    def quoted(arg):
        key, eq, value = arg.partition("=")
        spaced = eq and key in QUEUE_KEYS and value[:1] not in ("'", '"') and len(value.split()) > 1
        return f"{key}={shlex.quote(value)}" if spaced and "#" not in value else arg
    return " ".join(map(quoted, request))


def read_queue(path):
    """The lines of the queue that ask for something, usable or not."""
    try:
        with open(path) as f:
            return [l.rstrip("\n") for l in f if l.partition("#")[0].strip()]
    except OSError:
        return []


# ---------------------------------------------------------------- job construction

def manifest_entries():
    entries = {}
    for manifest, _ in rb.SETS.values():
        for e in json.load(open(os.path.join(ROOT, manifest)))["entries"]:
            entries[e["id"]] = e
    return entries


def with_order(entry_id, order):
    """The job name for `entry_id` classified with a fixed operand order: `bench/GO [asc]`."""
    return f"{entry_id} [{order}]" if order else entry_id


def base_job(name):
    """The manifest id of a job name made by `with_order`."""
    return name.split(" [", 1)[0]


def java_timeout(limit):
    """The time Java Pellet gets in a job limited to `limit` seconds: less than the job, as only the
    container's own limit stops the container (killing the job stops just the docker client)."""
    return str(max(int(limit) - 60, int(limit) // 2, 1))


def java_job(entries, entry_id, stage, timeout, note=""):
    """Java Pellet's timing of one manifest id (gold-standard/time_pellet.sh, docker, capped by MEM/TIMEOUT)."""
    e = entries.get(entry_id)
    skip = (f"no manifest entry {entry_id}" if e is None else "no docker" if not shutil.which("docker")
            else f"no data {e['path']}" if not os.path.exists(os.path.join(rb.DATA, e["path"])) else None)
    # The JVM runs in the container (its own memory cap); the scope only holds the docker client.
    return Job(entry_id, JAVA, stage, [JAVA_SCRIPT, entry_id], {"TIMEOUT": java_timeout(timeout)}, 1,
               timeout, note=note, skip=skip)


def heap_gb(mem_gb):
    """The java heap for a job capped at `mem_gb`."""
    return max(mem_gb - 2, 1)


def java_env(mem_gb):
    """Heaps for the JVMs diff_reasoners.py and robot start inside a job capped at `mem_gb`."""
    heap = f"{heap_gb(mem_gb)}g"
    return {"ELK_XMX": heap, "ROBOT_JAVA_ARGS": f"-Xmx{heap}"}


def compare_job(entries, entry_id, stage, timeout, rundir, mem_gb=None, note=""):
    """pellet-rs and whelk-rs against ELK on one manifest id; `timeout` is per reasoner."""
    e = entries.get(entry_id)
    path = os.path.join(rb.DATA, e["path"]) if e else None
    skip = (f"no manifest entry {entry_id}" if e is None else f"no data {path}" if not os.path.exists(path)
            else next((f"no binary {rb.BINS[t]}" for t in ("pellet-rs", "whelk-rs", "elk")
                       if not os.path.exists(rb.BINS[t])), None))
    argv = [sys.executable, "-I", COMPARE_SCRIPT, "--reference", COMPARE_REFERENCE, "-r", COMPARE_REASONERS,
            "--fail-on", "", "--timeout", str(timeout), "--limit", str(COMPARE_LIMIT), path or entry_id]
    mem = mem_gb or COMPARE_MEM_GB
    env = {**java_env(mem), "PELLET_RS": rb.BINS["pellet-rs"], "WHELK": rb.BINS["whelk-rs"],
           "TMPDIR": rundir}  # conversions of big ontologies: not /tmp, which is RAM
    # Three reasoners one after the other, and two conversions at most.
    return Job(entry_id, COMPARE, stage, argv, env, mem, 3 * timeout + 600, note=note or "against ELK; not a gate",
               skip=skip, gate=False)


def bench_job(entries, with_imports, entry_id, tool, stage, timeout, mem_gb=None, extra=(), prof=True,
              note="", order=None, rundir=None):
    """A classify job for one manifest id, built from run_bench's command lines. `order` ("desc" or "asc")
    fixes pellet-rs's operand order (--operand-order; TASK-201)."""
    if tool == JAVA:
        return java_job(entries, entry_id, stage, timeout, note)
    if tool == COMPARE:
        return compare_job(entries, entry_id, stage, timeout, rundir, mem_gb, note)
    e = entries.get(entry_id)
    if e is None:
        return Job(entry_id, tool, stage, [], skip=f"no manifest entry {entry_id}", note=note)
    source = os.path.join(rb.DATA, e["path"])
    name = entry_id.split("/", 1)[1]
    path = rb.tool_input(tool, source, name)
    skip, convert = None, None
    if not os.path.exists(rb.BINS[tool]):
        skip = f"no binary {rb.BINS[tool]}"
    elif not os.path.exists(source):
        skip = f"no data {source}"
    elif not os.path.exists(path):
        if tool == "whelk-rs" and shutil.which(dr.BIN["robot"]):
            convert = (source, path)  # made by `with_conversions`
        else:
            skip = f"no {rb.INPUTS[tool][1]} input for {tool}"
    mem = mem_gb or BIG_MEM_GB.get(entry_id, DEFAULT_MEM_GB)
    try:
        argv = rb.command(tool, path, timeout, heap_gb(mem))
    except dr.Skip as s:
        argv, skip = [], skip or str(s)
    env = {}
    if tool == "pellet-rs":
        argv += list(extra)
        if order:
            argv += ["--operand-order", order]
        env["PELLET_PROF"] = "1" if prof else ""
        if name in with_imports:
            argv += ["--catalog", os.path.join(rb.DATA, "imports/catalog.xml")]
    return Job(with_order(entry_id, order if tool == "pellet-rs" else None), tool, stage, argv, env, mem, timeout,
               hash_stdout=tool == "pellet-rs", discard_stdout=True, convert=convert,
               note=note, skip=skip)


def convert_job(job, source, target, mem_gb=None):
    """The ROBOT conversion of `source` to `target` that `job` needs, run (and capped) as its own job so that
    its time is not the reasoner's. Written to a side file first: a killed run leaves no truncated input."""
    fmt = os.path.splitext(target)[1][1:]
    part = f"{target}.part.{fmt}"
    script = '[ -e "$3" ] || { mkdir -p "$(dirname "$3")" && "$0" convert --input "$1" --output "$2" && mv "$2" "$3"; }'
    return Job(job.name, "robot", job.stage, ["bash", "-c", script, dr.BIN["robot"], source, part, target],
               java_env(mem_gb or job.mem_gb), mem_gb or job.mem_gb, job.timeout, note=f"{fmt} input for {job.tool}")


def with_conversions(jobs):
    """`jobs` with each missing input conversion in front of the first job that needs it."""
    out, planned = [], set()
    for j in jobs:
        if j.convert and not j.skip and j.convert[1] not in planned:
            planned.add(j.convert[1])
            out.append(convert_job(j, *j.convert))
        out.append(j)
    return out


def queue_jobs(args, entries, with_imports, budget_min):
    """The queued requests. One is not started, and so stays queued, unless its whole time limit is left (or,
    for a limit beyond the stage budget, nearly the whole stage): a cut run would be consumed as a timeout."""
    jobs = []
    for line in read_queue(args.queue):
        try:
            entry_id, opts, note = parse_queue_line(line)
        except ValueError as e:  # reported and left queued: it must not stop the run
            jobs.append(Job(" ".join(line.split()), "-", "queue", [], skip=f"bad queue line: {e}"))
            continue
        job = bench_job(entries, with_imports, entry_id, opts.get("tool", "pellet-rs"), "queue",
                        int(opts.get("timeout", args.job_timeout)),
                        int(opts["mem"]) if "mem" in opts else None,
                        shlex.split(opts.get("extra", "")), opts.get("prof", "1") != "0", note or "queued",
                        rundir=args.rundir)
        job.queue_line = line
        job.min_s = min(job.timeout, max(budget_min * 60 - 60, 0))
        jobs.append(job)
    return with_conversions(jobs)


def queue_stage(args, entries, with_imports, budgets):
    return ("queue", budgets["queue"], queue_jobs(args, entries, with_imports, budgets["queue"]))


def big_stages(args, entries, with_imports, budgets):
    """The large ontologies: the `bench` and `compare` stages. pellet-rs's jobs come first, so a short budget
    cuts the other tools' timings."""
    ids = args.ids or BENCH_IDS
    jobs = [bench_job(entries, with_imports, i, t, "bench", args.job_timeout, args.mem,
                      prof=not args.no_prof, order=o)
            for t in args.tools for i in ids for o in (args.orders if t == "pellet-rs" else [None])]
    compared = [compare_job(entries, i, "compare", args.compare_timeout, args.rundir, args.mem)
                for i in args.ids or COMPARE_IDS]
    return [("bench", budgets["bench"], with_conversions(jobs)), ("compare", budgets["compare"], compared)]


def nightly_stages(args, entries, with_imports):
    budgets = {**BUDGETS["nightly"], **args.budgets}
    return [queue_stage(args, entries, with_imports, budgets), *big_stages(args, entries, with_imports, budgets)]


def chain_implied_count(err_text):
    """The number of chain-implied axioms a `PELLET_PROF` run reported last, or None: it never prepared the
    tableau (an EL ontology is saturated), or stopped before."""
    found = IMPLIED_LINE.findall(err_text)
    return int(found[-1]) if found else None


def read_implied(result):
    try:
        return chain_implied_count(open(result["err"], errors="replace").read())
    except OSError:
        return None


def without_would_repeat(with_job):
    """Why there is no point in running without chain_implied after `with_job`, or None: that did not run
    (there is nothing to compare with), or it would be the same run."""
    res = with_job.result
    if res is None:
        return "the run with chain_implied did not run"
    n = read_implied(res)
    if n == 0 or (n is None and res["status"] == "ok"):
        return "no chain-implied axioms: the same run" if n == 0 else "tableau not used: the same run"
    return None


def no_input(convert):
    """Why a job that reads the target of `convert` (or None) cannot run now, or None."""
    return "no input: the conversion has not made it" if convert and not os.path.exists(convert[1]) else None


def last_runs(history, tool):
    """{job: date of its latest run} for the jobs of `tool`: what a rotating stage orders by."""
    return {r["job"]: r["date"] for r in history if r["tool"] == tool and r["status"] != "skipped"}


def chain_dr_jobs(args, history):
    """TASK-237: each ontology of CHAIN_DR_FILE classified by pellet-rs with chain_implied and then without it
    (PELLET_NO_CHAIN_IMPLIED), from a ROBOT conversion to OFN of the ontology-corpus download. The ones run
    longest ago come first (never run: smallest first), so a stage budget too small for all of them covers
    the set over several nights."""
    corpus = os.path.join(os.environ.get("ONT_CORPUS", os.path.expanduser("~/src/rust/ontology-corpus")), "corpus")
    with open(CHAIN_DR_FILE) as f:
        entries = json.load(f)["entries"]
    wanted = args.chain_dr_ids.split(",") if args.chain_dr_ids else []
    if wanted:
        entries = [e for e in entries if e["name"] in wanted]
    last = last_runs(history, "pellet-rs")
    entries.sort(key=lambda e: (last.get(f"chain-dr/{e['name']}", ""), e["mb"]))
    timeout, jobs = args.chain_dr_timeout, []
    for e in entries:
        name = f"chain-dr/{e['name']}"
        source = os.path.join(corpus, e["name"] + ".gz")  # robot reads gzip
        path = os.path.join(rb.DATA, "bench-corpus/chain-dr", e["name"] + ".ofn")
        skip, convert = None if e["name"] in wanted else CHAIN_DR_UNUSABLE.get(e["name"]), None
        if skip:
            pass
        elif not os.path.exists(rb.BINS["pellet-rs"]):
            skip = f"no binary {rb.BINS['pellet-rs']}"
        elif not os.path.exists(path):
            if not os.path.exists(source):
                skip = f"no data {source}"
            elif not shutil.which(dr.BIN["robot"]):
                skip = "no robot to convert the input"
            else:
                convert = (source, path)

        def job(job_name, env, **kw):
            return Job(job_name, "pellet-rs", "chain-dr", rb.command("pellet-rs", path, timeout),
                       {"PELLET_PROF": "1", **env}, DEFAULT_MEM_GB, timeout, hash_stdout=True,
                       note=f"{e['mb']} MB", skip=skip, **kw)

        # Both runs of a pair have their whole time limit, or neither starts: a cut run measures nothing.
        on = job(name, {}, min_s=2 * timeout, skip_when=lambda c=convert: no_input(c))
        off = job(name + NO_IMPLIED, {"PELLET_NO_CHAIN_IMPLIED": "1"}, min_s=timeout,
                  skip_when=lambda c=convert, on=on: no_input(c) or without_would_repeat(on))
        if convert:
            conv = convert_job(on, *convert, mem_gb=CHAIN_DR_CONVERT_MEM_GB)
            conv.timeout = max(timeout, 600)
            jobs.append(conv)
        jobs += [on, off]
    return jobs


def chain_dr_table(rows):
    """Time with and without chain_implied per ontology of the `chain-dr` stage, or [] if none ran."""
    ours = {r["job"]: r for r in rows if r["stage"] == "chain-dr" and r["tool"] == "pellet-rs"}
    out = []
    for name, on in ours.items():
        if name.endswith(NO_IMPLIED) or on["status"] == "skipped":
            continue
        off = ours.get(name + NO_IMPLIED, {"status": "skipped", "wall_s": 0, "checksum": "-"})
        implied = re.search(r"implied=(\S+)", on["note"])
        both = on["status"] == off["status"] == "ok"
        answers = ("same" if on["checksum"] == off["checksum"] else "DIFFER") if both else "-"
        without = "-" if off["status"] == "skipped" else f"{off['status']} {off['wall_s']}"
        out.append(f"| {name} | {implied.group(1) if implied else '-'} | {on['status']} {on['wall_s']} | "
                   f"{without} | {answers} |")
    if not out:
        return []
    return ["| ontology | chain-implied axioms | with: status wall s | without: status wall s | answers |",
            "|---|---|---|---|---|"] + out


def cargo_job(stage, test, env, mem_gb, timeout, filters=(), gate=True, note="", name=None, **kw):
    argv = ["cargo", "test", "--release", "--test", test, *filters, "--", "--nocapture"]
    return Job(name or stage, "cargo", stage, argv, env, mem_gb, timeout, note=note, gate=gate, **kw)


def w3c_manifest():
    """The W3C export manifest (conformance/export.sh): this checkout's data, else the main worktree's
    (a feature worktree is one level deeper), as tests/common does."""
    for base in (ROOT, os.path.join(ROOT, "../main"), os.path.join(ROOT, "../../main")):
        path = os.path.join(base, "conformance/data/export/manifest.tsv")
        if os.path.exists(path):
            return path
    return None


def w3c_extra_cases(path):
    """The W3C cases outside the gate that tests/w3c.rs can run (status other than Approved and Proposed, in the
    DL profile, premise exported or recovered): [(id, status)]."""
    with open(path) as f:
        rows = [l.rstrip("\n").split("\t") for l in f][1:]
    return [(r[0], r[2]) for r in rows if r[2] not in ("APPROVED", "PROPOSED") and "DL" in r[3].split(",")
            and (r[6] == "ok" or r[6].startswith("recovered:"))]


# W3C extra cases that need more than `--w3c-extra-timeout` (TASK-229, TASK-226): id -> (seconds, GB of memory).
# They did not finish in 120 s under 6 GB; the night run finds out what 600 s under 8 GB does.
W3C_EXTRA_HEAVY = {f"WebOnt-description-logic-{n}": (600, 8) for n in (662, 663, 664, 903)}


def w3c_extra_stage(args, history=()):
    """TASK-222: the null-status and EXTRACREDIT W3C cases, each its own process (W3C_ONLY) with its own memory cap
    and time limit, so one that overflows its stack, runs out of memory or hangs costs only itself (the combined
    run once hit its 1500 s timeout). The case cap `--w3c-extra-timeout` is the test's own limit; the process
    gets that plus a minute (cargo, the manifest, the model of a timed-out case winding down). Not a gate.

    The heavy cases do not all fit the budget, so they rotate: the one run longest ago comes first, and one is
    not started without its whole limit. Which of them run differs from night to night, so each has result
    counts of its own, compared with its own last run, and is left out of the stage's sums."""
    manifest = w3c_manifest()
    cap = args.w3c_extra_timeout
    if manifest is None:
        return [Job("w3c-extra", "cargo", "w3c-extra", [], skip="no conformance/data/export/manifest.tsv")]
    last = last_runs(history, "cargo")

    def turn(case):  # the heavy cases last: they can use the whole stage budget
        heavy = case[0] in W3C_EXTRA_HEAVY
        return heavy, last.get(f"w3c-extra/{case[0]}", "") if heavy else ""

    jobs = []
    for i, status in sorted(w3c_extra_cases(manifest), key=turn):
        # The heavy ones (TASK-229) get a night-sized limit and cap; the others the quick one.
        heavy, name = i in W3C_EXTRA_HEAVY, f"w3c-extra/{i}"
        case_cap, mem = W3C_EXTRA_HEAVY.get(i, (cap, 4))
        jobs.append(cargo_job("w3c-extra", "w3c", {"W3C_ONLY": i, "W3C_ALSO_STATUS": status,
                                                    "W3C_TIMEOUT_SECS": str(case_cap)},
                              mem, case_cap + 60, gate=False, note=f"not a gate; {status}", name=name,
                              min_s=case_cap + 60 if heavy else 0, metrics=name if heavy else None))
    return jobs


RANDOM_SCRIPT = os.path.join(ROOT, "gold-standard/random_night.sh")
RANDOM_DEFAULT = "merge:8:2000,merge:12:2000,merge:16:2000,funcinv:10:1000,funcinv:15:1000,finkey:8:1000,pigkey:8:1000"


def random_job(args, timeout):
    """TASK-209: random ontologies (random_alc.py modes) against Java Pellet, `MODE:SIZE:COUNT,...`; the seed
    is the date, so each night is new. Not a gate: a difference is a finding to look at, not a failed night."""
    specs = [x for x in args.random_specs.split(",") if x]
    seed = int(time.strftime("%Y%m%d"))
    return Job("random", "shell", "random",
               ["bash", RANDOM_SCRIPT, str(seed), os.path.join(args.rundir, "random"), *specs],
               {}, 8, timeout, gate=False, note=f"seed {seed}; compared with the previous run only")


def overnight_stages(args, entries, with_imports):
    """In order of what must not be lost to the deadline: the gates, the queue, then the optional stages."""
    budgets = {**BUDGETS["overnight"], **args.budgets}
    history = read_history(os.path.join(args.dir, "history.tsv"))  # what the rotating stages order by
    secs = lambda stage: int(budgets[stage] * 60)  # the stage budget is the job limit
    rt = cargo_job("roundtrip", "roundtrip",
                   {"ROUNDTRIP_FULL": "1", "ROUNDTRIP_CLASSIFY_SECS": str(args.roundtrip_timeout),
                    "ROUNDTRIP_CLASSIFY": args.roundtrip_classify,
                    "ROUNDTRIP_CLASSIFY_BUDGET_SECS": str(args.roundtrip_classify_budget),
                    "ROUNDTRIP_REPORT_DIR": os.path.join(args.rundir, "roundtrip")}, 8, secs("roundtrip"))
    rt_cmd = args.roundtrip_cmd or os.environ.get("NIGHTLY_ROUNDTRIP_CMD", "")
    if rt_cmd:  # an override replaces tests/roundtrip.rs
        rt = Job("roundtrip", "cargo", "roundtrip", ["bash", "-c", rt_cmd], {}, 8, secs("roundtrip"))
    stages = [
        ("conformance", budgets["conformance"], [cargo_job(
            "conformance", "conformance", {"CONFORMANCE_TIMEOUT_SECS": str(args.conformance_timeout)}, 8,
            secs("conformance"), filters=["pellet_rs_over_the_el_corpus"])]),
        ("w3c", budgets["w3c"], [cargo_job("w3c", "w3c", {"W3C_TIMEOUT_SECS": str(args.w3c_timeout)}, 8,
                                           secs("w3c"))]),
        ("roundtrip", budgets["roundtrip"], [rt]),
        ("bioportal", budgets["bioportal"], [cargo_job(
            "bioportal", "bioportal",
            {"BIOPORTAL_FULL": "1", "BIOPORTAL_TIMEOUT_SECS": str(args.bioportal_timeout),
             "BIOPORTAL_REPORT_DIR": os.path.join(args.rundir, "bioportal")}, 10, secs("bioportal"))]),
        queue_stage(args, entries, with_imports, budgets),
    ]
    if args.w3c_extra:  # TASK-222
        stages.append(("w3c-extra", budgets["w3c-extra"], w3c_extra_stage(args, history)))
    if args.random:
        stages.append(("random", budgets["random"], [random_job(args, secs("random"))]))
    if args.with_big:
        stages += big_stages(args, entries, with_imports, budgets)
        # Last: its ontologies rotate from night to night, so cutting it loses least.
        stages.append(("chain-dr", budgets["chain-dr"], chain_dr_jobs(args, history)))
    return stages


PROFILES = {"nightly": nightly_stages, "overnight": overnight_stages}


# ---------------------------------------------------------------- running a job

def checksum_lines(path):
    """sha256 of the sorted lines (class hierarchy output has no stable order)."""
    with open(path, "rb") as f:
        return hashlib.sha256(b"".join(sorted(f))).hexdigest()[:16]


def oom_killed(scope):
    """Whether systemd stopped `scope` because the kernel's OOM killer hit it; the failed unit is then
    cleared. systemd ends the other processes of such a scope with SIGTERM, so the exit status does not say."""
    systemctl = ["systemctl", "--user"]
    result = subprocess.run(systemctl + ["show", "--property=Result", "--value", scope],
                            capture_output=True, text=True).stdout.strip()
    if result != "oom-kill":
        return False
    subprocess.run(systemctl + ["reset-failed", scope], capture_output=True)
    return True


def unit_peak(scope):
    """The peak memory (bytes) systemd kept for `scope`, else 0: it keeps a failed unit (OOM-killed), not
    one that was stopped."""
    value = subprocess.run(["systemctl", "--user", "show", "--property=MemoryPeak", "--value", scope],
                           capture_output=True, text=True).stdout.strip()
    return int(value) if value.isdigit() else 0


def cgroup_usage(pid, scope):
    """(peak memory in bytes, user seconds) of `scope`'s cgroup, found through its process `pid`; None if
    `pid` is not (or no longer) in it. The peak includes page cache, as the memory cap does."""
    try:
        with open(f"/proc/{pid}/cgroup") as f:
            path = f.read().strip().rpartition("::")[2]
        if os.path.basename(path) != scope:  # systemd-run has not moved into it yet
            return None
        with open(f"/sys/fs/cgroup{path}/memory.peak") as f:
            peak = int(f.read())
        with open(f"/sys/fs/cgroup{path}/cpu.stat") as f:
            stat = dict(line.split() for line in f)
        return peak, int(stat["user_usec"]) / 1e6
    except (OSError, ValueError, KeyError):
        return None


def run_job(job, timeout, rundir, systemd=True):
    """Run `job` capped and timed out; returns a result dict. `rss` (MB) and `user` (s) are /usr/bin/time's.
    For a job that was killed or timed out here, or one it did not report on, they are the scope's cgroup
    figures (`cgroup` is then True), or None."""
    stem = safe = f"{job.stage}-{job.tool}-{job.name}".replace("/", "_")
    n = 1
    while os.path.exists(os.path.join(rundir, safe + ".err")):  # queued requests can repeat a job
        n += 1
        safe = f"{stem}-{n}"
    out_path, err_path = os.path.join(rundir, safe + ".out"), os.path.join(rundir, safe + ".err")
    # /usr/bin/time reports the child's peak RSS; wait4 on our own fork would include the python
    # parent's size at fork time, so its figures are never used.
    rss_path = os.path.join(rundir, safe + ".rss")
    argv = ["/usr/bin/time", "-f", "%M %U", "-o", rss_path] + job.argv if os.path.exists("/usr/bin/time") else job.argv
    scope = f"pellet-night-{os.getpid()}-{time.time_ns()}.scope"
    if systemd:
        argv = ["systemd-run", "--user", "--scope", "--quiet", f"--unit={scope}", "-p", f"MemoryMax={job.mem_gb}G",
                "-p", "MemorySwapMax=0", "--"] + argv
    env = {**os.environ, **{k: v for k, v in job.env.items() if v}}
    if "PELLET_PROF" in job.env and not job.env["PELLET_PROF"]:
        env.pop("PELLET_PROF", None)
    t0, killed, usage = time.time(), False, None
    with open(out_path, "w") as fo, open(err_path, "w") as fe:
        p = subprocess.Popen(argv, stdout=fo, stderr=fe, cwd=job.cwd, env=env, start_new_session=True)
        while True:
            if systemd:
                usage = cgroup_usage(p.pid, scope) or usage  # gone with the scope, so read while it runs
            pid, st, _ = os.wait4(p.pid, os.WNOHANG)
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
    peak = usage[0] if usage else 0
    if status.startswith("error"):
        kept = unit_peak(scope) if systemd else 0  # asked first: oom_killed clears the unit
        if systemd and oom_killed(scope) or rc in (-9, 137):
            status, peak = "killed(oom?)", max(peak, kept)
    checksum = "-"
    if status == "ok" and job.hash_stdout:
        checksum = checksum_lines(out_path)
    if job.discard_stdout:
        os.remove(out_path)
        out_path = None
    rss_mb, user, cgroup = None, None, False
    if not (killed or status == "killed(oom?)"):  # else it may be gone before its child, or report only that
        try:
            with open(rss_path) as f:
                kb, user = f.read().split()[-2:]
            rss_mb, user = int(kb) / 1024, float(user)
        except (OSError, ValueError):
            user = None
    if job.tool == JAVA:  # the JVM is in a container: the scope and /usr/bin/time see only the docker client
        rss_mb = user = None
    elif rss_mb is None and peak:  # an OOM kill can come before any poll: a peak but no user time
        rss_mb, user, cgroup = peak / 2**20, usage[1] if usage else None, True
    return dict(status=status, wall=wall, user=user, rss=rss_mb, cgroup=cgroup, checksum=checksum,
                out=out_path, err=err_path)


# ---------------------------------------------------------------- Java Pellet timing, operand orders

def parse_java_line(text):
    """Status and timings from the last line of gold-standard/time_pellet.sh:
    `id status load_ms consistency_ms classify_ms total_ms docker_wall_s` -> (status, note)."""
    lines = [l.split("\t") for l in text.splitlines() if l.count("\t") >= 6]
    if not lines:
        return "error(no result line)", ""
    f = lines[-1]
    if f[1] != "ok":
        return f[1], ""
    return "ok", f"jvm_total_s={int(f[5]) / 1000:.2f} classify_s={int(f[4]) / 1000:.2f}"


JAVA_NOTE = re.compile(r"jvm_total_s=([\d.]+) classify_s=([\d.]+)")


def java_table(rows):
    """The comparison of pellet-rs's wall time with Java Pellet's, per job run with both:
    table lines, or [] if there is no Java row."""
    java = {r["job"]: r for r in rows if r["tool"] == JAVA}
    out = []
    for r in rows:
        j = java.get(base_job(r["job"])) if r["tool"] == "pellet-rs" else None
        if j is None:
            continue
        m = JAVA_NOTE.search(j["note"])
        rs = float(r["wall_s"]) if r["status"] == "ok" else None
        jv = float(m.group(1)) if m and j["status"] == "ok" else None
        ratio = f"{rs / jv:.2f}" if rs is not None and jv else "-"
        out.append(f"| {r['job']} | {r['status']} {r['wall_s']} | {j['status']} "
                   f"{m.group(1) + ' (classify ' + m.group(2) + ')' if m else '-'} | {ratio} |")
    if not out:
        return []
    return ["| job | pellet-rs wall s | Java Pellet JVM total s | pellet-rs / Java |", "|---|---|---|---|"] + out


def order_disagreements(rows):
    """Jobs whose answer checksums differ between operand orders (the order may change times, never
    answers): [(manifest id, {name: checksum})]."""
    by_id = {}
    for r in rows:
        if r["tool"] == "pellet-rs" and r["status"] == "ok" and r["checksum"] != "-":
            by_id.setdefault(base_job(r["job"]), {})[r["job"]] = r["checksum"]
    return [(i, cs) for i, cs in by_id.items() if len(set(cs.values())) > 1]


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


def figure(value, places):
    """A measurement for the history and the report: `-` if there is none."""
    return "-" if value is None else f"{value:.{places}f}"


def append_history(path, rows):
    new = not os.path.exists(path)
    with open(path, "a") as f:
        if new:
            f.write("\t".join(HEADER) + "\n")
        for r in rows:
            f.write("\t".join(str(r[h]) for h in HEADER) + "\n")


SUMMARY_MARKERS = ("compare ", "test result", "conformance [", "bioportal stage 2", "agree ", "consistency checked",
                   "total wall-clock", "roundtrip: ", "per syntax differing", "classification: compared", "regressions", "roundtrip problems",
                   "random ", "Fail\t", "UnexpectedPass\t", "DISAGREE", "FAILED")


def read_lines(paths):
    lines = []
    for path in paths:
        try:
            lines += [l.rstrip() for l in open(path, errors="replace") if l.strip()]
        except OSError:
            pass
    return lines


def tail_summary(lines, n=14):
    """The summary lines of a cargo test stage: libtest's `test result:` and the runners' own summaries
    (printed to stderr with --nocapture, so the caller passes every stream), else the last lines."""
    key = [l for l in lines if l.lstrip().startswith(SUMMARY_MARKERS)]
    return (key or lines)[-n:]


# ---------------------------------------------------------------- result counts and baselines

# Summary lines of the test runners -> named counts. Each field is "good" (must not drop), "bad" (must
# not rise), "exact" (must not change) or "info" (a change is reported but is not a regression).
METRIC_LINES = [
    (re.compile(r"conformance \[(?P<label>.+?)\]: \d+ cases: (\d+) pass, (\d+) fail, (\d+) known fail, "
                r"(\d+) unexpected pass, (\d+) skip"),
     [("pass", "good"), ("fail", "bad"), ("known", "info"), ("unexpected", "bad"), ("skip", "info")]),
    (re.compile(r"(?P<label>)agree (\d+) \| known disagreement (\d+) \| DISAGREE (\d+) \| timeout (\d+)"),
     [("agree", "good"), ("known", "info"), ("disagree", "bad"), ("timeout", "bad")]),
    (re.compile(r"roundtrip: \d+ documents: same (?P<label>)(\d+) \| known (\d+) \| DIFFER (\d+) \| FAILED (\d+)"),
     [("same", "good"), ("known", "info"), ("differ", "bad"), ("failed", "bad")]),
    # Info only: a classification difference in an unlisted document already makes its row (and the stage) DIFFER.
    (re.compile(r"classification: compared (?P<label>)(\d+), differing (\d+), not compared (\d+), over budget (\d+)"),
     [("cls_compared", "info"), ("cls_differ", "info"), ("cls_unchecked", "info"), ("cls_budget", "info")]),
    # TASK-209: one line per mode and size; known deviations make some differences, so only a change counts.
    (re.compile(r"^random (?P<label>\w+ \d+): (\d+) ontologies, (\d+) differ"), [("n", "info"), ("differ", "bad")]),
    # TASK-204, TASK-300: against ELK. What ELK entails and pellet-rs does not is a failure; the extras are
    # entailments beyond EL, so there both a new one and a lost one count.
    (re.compile(r"^compare (?P<label>\S+ \S+): (\d+) missing, (\d+) extra"), [("missing", "bad"), ("extra", "exact")]),
]
KINDS = {name: kind for _, fields in METRIC_LINES for name, kind in fields}
# Expected counts (TASK-202; as the night run of 2026-12-05 had them); a key is "<stage>: <label>". Update
# them when a task changes them on purpose. The extra stage has none: it is compared with the previous run only.
# A "bad" count above its baseline is always a regression; GO's 14 entailments beyond ELK's are right answers
# (ELK ignores inverse properties; TASK-295, docs/nightly.md).
BASELINES = {
    "conformance: pellet-rs": {"pass": 172, "fail": 0, "known": 5, "skip": 54},
    "w3c: w3c EL (pellet-rs)": {"pass": 66, "fail": 0, "skip": 17},
    "w3c: w3c other DL (pellet-rs)": {"pass": 205, "fail": 0, "skip": 189},
    "bioportal: ": {"agree": 126, "known": 5, "disagree": 0, "timeout": 0},
    "compare: GO.ofn pellet-rs": {"missing": 0, "extra": 14},
}


def parse_metrics(stage, lines):
    """{"<stage>: <label>": {field: count}} from a stage's summary lines."""
    found = {}
    for line in lines:
        for rx, fields in METRIC_LINES:
            m = rx.search(line)
            if m:
                skip = rx.groupindex["label"]
                nums = [int(g) for i, g in enumerate(m.groups(), 1) if i != skip]
                found.setdefault(f"{stage}: {m.group('label')}", {}).update(zip((n for n, _ in fields), nums))
    return found


def add_metrics(found, new):
    """Add the counts of `new` to `found` (a stage of one job per case sums them)."""
    for key, counts in new.items():
        have = found.setdefault(key, {})
        for field, n in counts.items():
            have[field] = have.get(field, 0) + n


def judge(found, expected):
    """Differences of `found` from `expected` (same field names): (regressions, other changes) as texts."""
    reg, other = [], []
    for field, want in expected.items():
        got = found.get(field)
        if got == want:
            continue
        text = f"{field} {want} -> {'no count' if got is None else got}"
        kind = KINDS[field]
        worse = got is None or kind == "exact" or (kind == "good" and got < want) or (kind == "bad" and got > want)
        (reg if worse else other).append(text)
    return reg, other


def check_metrics(found, previous):
    """Per key: (counts, regressions, notes) against BASELINES and the previous run."""
    out = []
    for key, counts in found.items():
        reg, notes = [], []
        base, before = BASELINES.get(key), previous.get(key)
        if base and before:  # a changed baseline decides: the last good run must not hold an old "exact" count
            before = {f: v for f, v in before.items() if KINDS[f] != "exact" or f not in base}
        for what, expected in (("baseline", base), ("previous", before)):
            if expected:
                r, o = judge(counts, expected)
                reg += [f"{t} vs {what}" for t in r]
                notes += [f"{t} vs {what}" for t in o]
        # more failures or disagreements than expected (for the roundtrip: any) are never fine, however
        # long they have been there (the extra stage has no baseline: it is only compared with the previous run);
        # nor is anything ELK entails and pellet-rs does not
        if key in BASELINES or key.startswith("roundtrip") or (key.endswith(" pellet-rs") and "missing" in counts):
            expected = BASELINES.get(key, {})
            reg += [f"{f} = {v}" for f, v in counts.items()
                    if KINDS[f] == "bad" and v > expected.get(f, 0) and not any(t.startswith(f + " ") for t in reg)]
        out.append((key, counts, reg, notes))
    return out


def expected_keys(prefix, ontology):
    """The baselined result sets a `compare` job of `ontology` (a path) must report: a reasoner that did
    not answer prints no count, which must not pass."""
    return [k for k in BASELINES if k.startswith(f"{prefix}: {os.path.basename(ontology)} ")]


def read_metrics(path):
    """The counts of the last good runs. A comparison counted as one total (before TASK-300) says what was
    missing and extra only if it was zero; otherwise it is left out."""
    try:
        metrics = json.load(open(path))
    except (OSError, ValueError):
        return {}
    for key, counts in list(metrics.items()):
        if key.startswith(("compare: ", "queue: ")) and "differ" in counts:
            if counts["differ"]:
                del metrics[key]
            else:
                metrics[key] = {"missing": 0, "extra": 0}
    return metrics


def write_report(path, meta, stages, rows, log, checks):
    out = [f"# Night run {meta['stamp']} ({meta['profile']})", "",
           f"- rev {meta['rev']} on {meta['host']}; global deadline {meta['deadline_min']} min; "
           f"used {meta['used_min']:.1f} min",
           f"- start: {meta['start_state']}", f"- caps: {meta['caps']}", f"- run files: `{meta['rundir']}`", ""]
    out += ["## Stages", "", "| stage | budget min | carried over min | used min | jobs run | notes |",
            "|---|---|---|---|---|---|"]
    for name, budget, carried, used, ran, note in stages:
        out.append(f"| {name} | {budget} | {carried / 60:.1f} | {used / 60:.1f} | {ran} | {note} |")
    out += ["", "## Jobs", "", "| stage | job | tool | status | wall s | user s | peak RSS MB | checksum | change | note |",
            "|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        out.append(f"| {r['stage']} | {r['job']} | {r['tool']} | {r['status']} | {r['wall_s']} | {r['user_s']} | "
                   f"{r['max_rss_mb']} | {r['checksum']} | {r['change']} | {r['note']} |")
    jt = java_table(rows)
    if jt:
        out += ["", "## Java Pellet timing", "", *jt]
    ct = chain_dr_table(rows)
    if ct:
        out += ["", "## With and without chain_implied", "", *ct]
    flagged = [r for r in rows if any(f in r["change"] for f in ("CHANGED", "slower"))]
    out += ["", "## Changes since the last run", ""]
    out += [f"- **{r['change']}**: {r['tool']} {r['job']}" for r in flagged] or ["- none"]
    for i, cs in order_disagreements(rows):
        out.append(f"- **ORDER DISAGREEMENT** {i}: " + ", ".join(f"{n} {c}" for n, c in cs.items()))
    out += ["", "## Result counts against baselines and the previous run", ""]
    if checks:
        out += ["| stage: set | counts | baseline | verdict |", "|---|---|---|---|"]
        for key, counts, reg, notes in checks:
            base = BASELINES.get(key)
            out.append(f"| {key.rstrip(': ')} | {' '.join(f'{k} {v}' for k, v in counts.items()) or 'no count'} | "
                       f"{' '.join(f'{k} {v}' for k, v in base.items()) if base else '-'} | "
                       f"{'**REGRESSION** ' + '; '.join(reg) if reg else 'ok'}"
                       f"{(' (' + '; '.join(notes) + ')') if notes else ''} |")
        regs = [f"- **REGRESSION** {key.rstrip(': ')}: {t}" for key, _, reg, _ in checks for t in reg]
        out += ["", *regs] if regs else ["", "- no regressions"]
    else:
        out.append("- no result lines parsed")
    out += ["", "## Output of stage jobs", ""]
    for line in log:
        out.append(line)
    open(path, "w").write("\n".join(out) + "\n")


# ---------------------------------------------------------------- run

def consume(queue, ran):
    """Take the lines `ran` out of the queue file, once each: a request repeated in it stays queued
    for every time it has not run."""
    left = collections.Counter(ran)
    with open(queue) as f:
        lines = f.read().splitlines()
    keep = []
    for line in lines:
        if left[line]:
            left[line] -= 1
        else:
            keep.append(line)
    with open(queue, "w") as f:
        f.write("".join(l + "\n" for l in keep))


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
    reason = busy_reason(args.min_free_gb, args.max_load)  # before building: compiling is itself a load
    if reason:
        print(f"machine busy ({reason}): exiting without running")
        append_history(os.path.join(args.dir, "history.tsv"), [dict(
            zip(HEADER, [stamp, args.profile, git_rev(), "-", "-", "-", "skipped-busy", 0, 0, 0, "-", "-", reason]))])
        return 0
    if subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"]).returncode != 0:
        print("systemd-run --user --scope does not work here", file=sys.stderr)
        return 2
    os.makedirs(args.rundir, exist_ok=True)
    start_state = f"{mem_available_gb():.1f} GB available, load {os.getloadavg()[0]:.2f}"
    t_start = time.time()
    if args.build:
        if not build(args):
            return 2
        stages = PROFILES[args.profile](args, entries, with_imports)  # skip reasons depend on the new binary

    history_path = os.path.join(args.dir, "history.tsv")
    history, rev = read_history(history_path), git_rev()
    metrics_path = os.path.join(args.dir, "metrics.json")
    previous, found = read_metrics(metrics_path), {}
    deadline = t_start + args.deadline_min * 60
    rows, stage_rows, log, done_lines, bad = [], [], [], [], False
    meta = dict(stamp=stamp, profile=args.profile, rev=rev, host=socket.gethostname(),
                deadline_min=args.deadline_min, rundir=args.rundir,
                start_state=start_state,
                caps="MemoryMax per job (6G; GO, compare and chain-dr conversions 10G; stage tests 8-10G; build 8G), "
                     "MemorySwapMax=0")
    spare = 0.0  # seconds earlier stages left of their budgets
    for name, budget, jobs in stages:
        carried = spare if budget else 0.0  # a stage with no budget is switched off: it takes none of it
        allowed = budget * 60 + carried
        stage_end = min(time.time() + allowed, deadline)
        used0, ran, note = time.time(), 0, ""
        for job in jobs:
            row = dict(date=stamp, profile=args.profile, rev=rev, stage=name, job=job.name, tool=job.tool,
                       note=job.note)
            remaining = min(stage_end, deadline) - time.time()
            why = job.skip or (job.skip_when() if job.skip_when else None)
            need = max(args.min_job_s, job.min_s)
            if why or remaining < need:
                note = note or ("" if why else "budget exhausted")
                why = why or ("global deadline" if deadline - time.time() <= need else "stage budget")
                row.update(status="skipped", wall_s=0, user_s=0, max_rss_mb=0, checksum="-", change="-",
                           note=f"{job.note} {why}".strip())
            else:
                limit = min(job.timeout, remaining)
                if job.tool == JAVA:
                    job.env["TIMEOUT"] = java_timeout(limit)
                print(f"[{name}] {job.tool} {job.name} (timeout {limit:.0f}s)", flush=True)
                res = job.result = run_job(job, limit, args.rundir)
                ran += 1
                row.update(status=res["status"], wall_s=f"{res['wall']:.2f}", user_s=figure(res["user"], 2),
                           max_rss_mb=figure(res["rss"], 0), checksum=res["checksum"],
                           change=compare(history, (job.tool, job.name), res))
                row["note"] = f"{job.note} {os.path.relpath(res['err'], args.dir)}".strip()
                if res.get("cgroup"):
                    row["note"] += " peak=cgroup"
                if job.tool == JAVA and res["status"] == "ok":
                    row["status"], jnote = parse_java_line(open(res["out"]).read())
                    row["note"] = f"{row['note']} {jnote}".strip()
                if name == "chain-dr" and job.tool == "pellet-rs":
                    n = read_implied(res)
                    row["note"] += f" implied={'-' if n is None else n}"
                if "CHANGED" in row["change"] or (job.tool in ("cargo", "shell") and res["status"] != "ok" and job.gate):
                    bad = True
                if job.tool in ("cargo", "shell", COMPARE):
                    lines = read_lines([res["out"], res["err"]])
                    add_metrics(found, parse_metrics(job.metrics or name, lines))
                    if job.tool == COMPARE:
                        for key in expected_keys(job.metrics or name, job.argv[-1]):
                            found.setdefault(key, {})
                    log += [f"### {name} ({res['status']}, {res['wall'] / 60:.1f} min)", "```"] \
                        + tail_summary(lines) + ["```", ""]
                if getattr(job, "queue_line", None):  # only one that ran: a skipped one stays queued
                    done_lines.append((job.queue_line, row))
            rows.append(row)
        used = time.time() - used0
        if budget:
            spare = max(allowed - used, 0.0)
        stage_rows.append((name, budget, carried, used, ran, note))
    append_history(history_path, rows)
    if done_lines and args.queue_consume:
        with open(os.path.join(args.dir, "queue-done.tsv"), "a") as f:
            for line, row in done_lines:
                f.write("\t".join([stamp, line, row["status"], str(row["wall_s"]), str(row["max_rss_mb"]),
                                   row["change"], f"{stamp}-{args.profile}.md"]) + "\n")
        consume(args.queue, [line for line, _ in done_lines])
    bad = bad or bool(order_disagreements(rows))
    meta["used_min"] = (time.time() - t_start) / 60
    checks = check_metrics(found, previous)
    bad = bad or any(reg for _, _, reg, _ in checks)
    json.dump({**previous, **{k: c for k, c, reg, _ in checks if not reg}}, open(metrics_path, "w"), indent=1)
    report = os.path.join(args.dir, "reports", f"{stamp}-{args.profile}.md")
    write_report(report, meta, stage_rows, rows, log, checks)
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
    defaults = ", ".join(f"{v} {k}" for k, v in DEADLINE_MIN.items())
    r.add_argument("--deadline-min", type=float, default=None, help=f"global deadline (default {defaults})")
    r.add_argument("--budget", default="", help="stage budgets in minutes, e.g. bench=120,queue=30 (defaults: BUDGETS); "
                   "unused time passes to the next stage, 0 switches a stage off")
    r.add_argument("--tools", default="pellet-rs,whelk-rs,elk", help="comma list of pellet-rs,whelk-rs,elk,hermit-rs,rustdl,pellet-java "
                   "(Java Pellet in docker: a timing column in the report, no gold standard needed)")
    r.add_argument("--orders", default="", help="comma list of fixed operand orders (desc,asc) for pellet-rs: one "
                   "job per order, named `ID [order]`; answers must agree across orders (TASK-201)")
    r.add_argument("--ids", nargs="*", help="manifest ids instead of the default large set (e.g. corpus/FAO)")
    r.add_argument("--job-timeout", type=int, default=900, help="per bench job, seconds")
    r.add_argument("--compare-timeout", type=int, default=600, help="per reasoner in the `compare` stage, seconds")
    r.add_argument("--mem", type=int, default=None, help="MemoryMax GB for every bench job")
    r.add_argument("--no-prof", action="store_true", help="do not set PELLET_PROF=1")
    r.add_argument("--min-free-gb", type=float, default=16)
    r.add_argument("--max-load", type=float, default=max(2.0, (os.cpu_count() or 4) / 4))
    r.add_argument("--wait-backup", type=float, default=0, help="minutes to wait for ~/bin/local/backup")
    r.add_argument("--min-job-s", type=float, default=30, help="do not start a job with less time left")
    r.add_argument("--roundtrip-cmd", default="", help="replace the roundtrip stage's command (default: tests/roundtrip.rs)")
    r.add_argument("--roundtrip-timeout", type=int, default=60, help="per classification in the roundtrip stage, seconds")
    r.add_argument("--roundtrip-classify", default="owx", help="roundtrip stage: written copies to classify and compare "
                   "with the original: comma list of ofn,owx,rdf, `all` or `none` (TASK-250; `all` roughly doubles the classification time)")
    r.add_argument("--roundtrip-classify-budget", type=int, default=240, help="roundtrip stage: total seconds of "
                   "classification for the whole stage, 0 = unlimited; documents after it is spent are not compared")
    r.add_argument("--w3c-timeout", type=int, default=10, help="per W3C case, seconds")
    r.add_argument("--conformance-timeout", type=int, default=60, help="per conformance case, seconds")
    r.add_argument("--w3c-extra", action="store_true", help="overnight: also the W3C null-status/EXTRACREDIT cases (not a gate)")
    r.add_argument("--w3c-extra-timeout", type=int, default=10, help="per case of --w3c-extra, seconds")
    r.add_argument("--random", action="store_true", help="overnight: also the random cross-check against Java Pellet (stage `random`, not a gate; TASK-209)")
    r.add_argument("--random-specs", default=RANDOM_DEFAULT, help="MODE:SIZE:COUNT,... for --random (random_alc.py modes)")
    r.add_argument("--with-big", action="store_true", help="overnight: also the large-ontology bench, compare and chain-dr stages (budgets `bench`, `compare`, `chain-dr`)")
    r.add_argument("--chain-dr-timeout", type=int, default=300, help="per classification in the chain-dr stage, seconds")
    r.add_argument("--chain-dr-ids", default="", help="comma list of names of bench/chain_dr.json to run (default all)")
    r.add_argument("--build", action="store_true", help="build the release binary and test binaries after the busy check")
    r.add_argument("--build-timeout", type=int, default=2400, help="per build command, seconds")
    r.add_argument("--bioportal-timeout", type=int, default=60)
    r.add_argument("--queue", default=None)
    r.add_argument("--no-queue-consume", dest="queue_consume", action="store_false")
    r.add_argument("--dry-run", action="store_true", help="print the plan and exit")
    args = ap.parse_args()
    os.makedirs(args.dir, exist_ok=True)
    queue = os.path.join(args.dir, "queue.txt")
    if args.cmd == "enqueue":
        line = queue_line(args.request)
        try:
            parse_queue_line(line) or sys.exit("empty request")
        except ValueError as e:
            sys.exit(f"bad request: {e}")
        with open(queue, "a") as f:
            f.write(line + "\n")
        print(f"queued in {queue}: {line}")
        return 0
    if args.cmd == "queue":
        print("\n".join(read_queue(queue)) or "(empty)")
        return 0
    args.queue = args.queue or queue
    args.tools = [t for t in args.tools.split(",") if t]
    args.orders = [o for o in args.orders.split(",") if o] or [None]
    if any(o not in (None, "desc", "asc") for o in args.orders):
        sys.exit(f"unknown operand order in {args.orders}")
    if any(t not in rb.BINS and t != JAVA for t in args.tools):
        sys.exit(f"unknown tool in {args.tools}")
    args.budgets = parse_budgets(args.budget)
    if args.deadline_min is None:
        args.deadline_min = DEADLINE_MIN[args.profile]
    return execute(args)


if __name__ == "__main__":
    sys.exit(main())
