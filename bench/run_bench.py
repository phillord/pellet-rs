#!/usr/bin/env python3
"""Benchmark pellet-rs, whelk-rs, ELK, hermit-rs and rustdl over the corpus (TASK-31, TASK-149, TASK-204).

Usage: bench/run_bench.py [--timeout SECS] [--tool pellet-rs|whelk-rs|elk|hermit-rs|rustdl] [--set corpus|bench]
                          [ID_PREFIX ...] > results.tsv

For every manifest entry whose id starts with one of the prefixes (all if none), runs the tool's
classify as a child (one at a time, never overlapping other heavy jobs), and prints one TSV row per
ontology:
  id  bytes  status  wall_s  user_s  max_rss_mb  vs_gold  gold_s
status: ok | ok-no-gold | timeout | error(rc) | no-input. vs_gold: same | DIFF | - (pellet-rs and elk
only: compared with corpus/data/gold-standard/<id>.tsv as sorted line sets; the other tools print no
comparable output). gold_s: Pellet's classification time from `<id>.time` (gold-standard/run_corpus.sh;
JVM and load excluded) or "-". Ontologies that declare imports are loaded with the offline catalog
(pellet-rs only). Some tools read few syntaxes (whelk-rs: .owl/.rdf, RDF/XML; hermit-rs: .ofn/.owx): other
inputs are read from the ROBOT conversion `corpus/data/bench-corpus/<owl|ofn>/<name>.<owl|ofn>`
(bench/prepare_data.sh; bench/night.py makes missing ones for whelk-rs), status no-input without one.
elk is gold-standard/ElkTsv.java on the ELK in ROBOT's jar (compiled before timing; its wall time includes
the JVM start, the OWL API load and writing the TSV). `--set corpus` is the EL corpus (corpus/manifest.json,
ids `corpus/*`), `--set bench` the large ontologies (bench/manifest.json, ids `bench/*`). Env: PELLET_RS
(binary, default target/release/pellet-rs), WHELK, HERMIT_RS and RUSTDL (binaries, default in the sibling
checkouts), ROBOT_JAR, BENCH_MAX_GB (resident-memory cap, polled, default 8; for elk the java heap is 2 GB less
instead), BENCH_EXTRA (extra CLI args for pellet-rs, e.g. "--no-caches"), PELLET_DATA (corpus data dir).
For the nightly, memory-capped runner see bench/night.py (docs/nightly.md).
"""
import csv, json, os, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "conformance"))
import diff_reasoners as dr  # noqa: E402  (the sibling reasoners' locations, ELK's command line)

DATA = os.environ.get("PELLET_DATA", os.path.join(ROOT, "corpus/data"))  # gitignored: set it in a worktree
MAX_GB = int(os.environ.get("BENCH_MAX_GB", "8"))  # memory cap per run (resident GB, polled)
BINS = {
    "pellet-rs": os.environ.get("PELLET_RS", os.path.join(ROOT, "target/release/pellet-rs")),
    "whelk-rs": dr.BIN["whelk"],
    "elk": dr.robot_jar(),
    "hermit-rs": os.environ.get("HERMIT_RS", os.path.join(dr.ROOT, "hermit-rs/target/release/hermit")),
    "rustdl": dr.BIN["rustdl"],
}
# Tools that read few syntaxes: (extensions read, format converted to otherwise).
INPUTS = {"whelk-rs": (("owl", "rdf"), "owl"), "hermit-rs": (("ofn", "owx"), "ofn")}
SETS = {"corpus": ("corpus/manifest.json", "corpus/"), "bench": ("bench/manifest.json", "bench/")}


def command(tool, path, timeout, heap_gb=MAX_GB - 2):
    """The command line that classifies `path` with `tool`. For elk it compiles ElkTsv (once per process)
    and raises dr.Skip if that cannot be done; `heap_gb` is its java heap."""
    if tool == "pellet-rs":
        return [BINS[tool], "classify", path, "--format", "tsv", "--timeout", str(timeout)]
    if tool == "whelk-rs":
        return [BINS[tool], "-i", path, "--subsumptions"]
    if tool == "elk":
        return dr.elk_command(f"{heap_gb}g") + [path]
    if tool == "hermit-rs":
        return [BINS[tool], "-c", path]
    return [BINS[tool], "classify", path, "--pair-timeout-ms", "0"]


def run_capped(cmd, stdout, stderr, seconds, max_gb):
    """Run `cmd` to its end, killing it after `seconds` or when its resident memory exceeds `max_gb` GB
    (polled, not RLIMIT_AS: rustdl and JVMs reserve far more address space than they use, as
    diff_reasoners.watch). Returns (wait status, rusage, timed out, over the memory cap)."""
    t0 = time.time()
    p = subprocess.Popen(cmd, stdout=stdout, stderr=stderr)
    killed = oom = False
    while True:
        pid, st, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            return st, ru, killed, oom
        if time.time() - t0 > seconds:
            p.kill(); killed = True
        elif dr.resident_kb(p.pid) > max_gb * 2**20:
            p.kill(); oom = True
        time.sleep(0.02)


def tool_input(tool, path, name):
    """The file `tool` reads for the ontology at `path`: itself, or where its ROBOT conversion
    `bench-corpus/<fmt>/<name>.<fmt>` is (which need not exist)."""
    if tool not in INPUTS or path.endswith(tuple("." + x for x in INPUTS[tool][0])):
        return path
    fmt = INPUTS[tool][1]
    return os.path.join(DATA, "bench-corpus", fmt, f"{name}.{fmt}")


def gold_seconds(entry_id):
    """Pellet's classification seconds from `<id>.time`, or None."""
    try:
        line = open(os.path.join(DATA, "gold-standard", entry_id + ".time")).read().split()
        return float(line[2]) / 1000
    except (OSError, IndexError, ValueError):
        return None


def imports_names():
    """Names of the ontologies that declare imports (corpus/imports.lock.tsv)."""
    names = set()
    with open(os.path.join(ROOT, "corpus/imports.lock.tsv")) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            names.add(os.path.splitext(row["first_seen_in"])[0])
    return names


def main():
    args = sys.argv[1:]
    timeout, tool, which = 60.0, "pellet-rs", "corpus"
    while args[:1] and args[0].startswith("--"):
        flag, value = args[0], args[1]
        args = args[2:]
        if flag == "--timeout":
            timeout = float(value)
        elif flag == "--tool" and value in BINS:
            tool = value
        elif flag == "--set" and value in SETS:
            which = value
        else:
            sys.exit(__doc__)
    if tool in ("pellet-rs", "elk"):
        os.makedirs(os.path.join(ROOT, "target"), exist_ok=True)
    manifest_file, prefix = SETS[which]
    manifest = json.load(open(os.path.join(ROOT, manifest_file)))
    with_imports = imports_names()
    extra = os.environ.get("BENCH_EXTRA", "").split()
    print("id\tbytes\tstatus\twall_s\tuser_s\tmax_rss_mb\tvs_gold\tgold_s", flush=True)
    for e in manifest["entries"]:
        if not e["id"].startswith(prefix):
            continue
        if args and not any(e["id"].startswith(prefix + a) or e["id"] == a for a in args):
            continue
        path = os.path.join(DATA, e["path"])
        name = e["id"].split("/", 1)[1]
        size = os.path.getsize(path)
        path = tool_input(tool, path, name)
        if not os.path.exists(path):
            print(f"{e['id']}\t{size}\tno-input\t-\t-\t-\t-\t-", flush=True)
            continue
        try:
            cmd = command(tool, path, timeout) + (extra if tool == "pellet-rs" else [])
        except dr.Skip as s:
            sys.exit(str(s))
        if tool == "pellet-rs" and name in with_imports:
            cmd += ["--catalog", os.path.join(DATA, "imports/catalog.xml")]
        # Not /tmp: that is RAM and the output of a big ontology is large.
        tsv = tool in ("pellet-rs", "elk")  # prints the gold standard TSV
        out = os.path.join(ROOT, "target", f"bench-{os.getpid()}.out") if tsv else os.devnull
        t0 = time.time()
        with open(out, "w") as fo, tempfile.TemporaryFile() as err:
            st, ru, killed, oom = run_capped(cmd, fo, err, timeout + (30 if tool == "pellet-rs" else 0), MAX_GB)
            err.seek(0)
            stderr = err.read(1 << 16).decode(errors="replace")
        wall = time.time() - t0
        rc = -9 if killed or oom else os.waitstatus_to_exitcode(st)
        if rc == 0 and tool == "hermit-rs" and "pear-shaped" in stderr:
            rc = 1  # hermit-rs reports a parse failure and exits 0
        status = "ok" if rc == 0 else "oom" if oom else "timeout" if rc in (4, -9) else f"error({rc})"
        gold = os.path.join(DATA, "gold-standard", e["id"] + ".tsv")
        cmp = "-"
        if status == "ok":
            if not tsv:
                pass  # the other tools print nothing comparable
            elif os.path.exists(gold):
                cmp = "same" if sorted(open(out)) == sorted(open(gold)) else "DIFF"
            else:
                status = "ok-no-gold"
        gold_s = gold_seconds(e["id"])
        gold_s = "-" if gold_s is None else f"{gold_s:.2f}"
        print(f"{e['id']}\t{size}\t{status}\t{wall:.2f}\t{ru.ru_utime:.2f}\t"
              f"{ru.ru_maxrss/1024:.0f}\t{cmp}\t{gold_s}", flush=True)
        if out != os.devnull:
            os.remove(out)


if __name__ == "__main__":
    main()
