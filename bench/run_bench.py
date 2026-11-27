#!/usr/bin/env python3
"""Benchmark pellet-rs, hermit-rs and rustdl over the corpus (TASK-31, TASK-149).

Usage: bench/run_bench.py [--timeout SECS] [--tool pellet-rs|hermit-rs|rustdl] [--set corpus|bench]
                          [ID_PREFIX ...] > results.tsv

For every manifest entry whose id starts with one of the prefixes (all if none), runs the tool's
classify as a child (one at a time, never overlapping other heavy jobs), and prints one TSV row per
ontology:
  id  bytes  status  wall_s  user_s  max_rss_mb  vs_gold  gold_s
status: ok | timeout | error(rc) | no-gold-standard. vs_gold: same | DIFF | - (pellet-rs only:
compared with corpus/data/gold-standard/<id>.tsv as sorted line sets; the other tools print no
comparable output). gold_s: Pellet's classification time from `<id>.time` (gold-standard/run_corpus.sh;
JVM and load excluded) or "-". Ontologies that declare imports are loaded with the offline catalog
(pellet-rs only). `--set corpus` is the EL corpus (corpus/manifest.json, ids `corpus/*`), `--set bench`
the large ontologies (bench/manifest.json, ids `bench/*`). Env: PELLET_RS (binary, default
target/release/pellet-rs), HERMIT_RS and RUSTDL (binaries, default in the sibling checkouts),
BENCH_MAX_GB (address-space cap, default 8), BENCH_EXTRA (extra CLI args, e.g. "--no-caches").
"""
import csv, json, os, resource, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "corpus/data")
LIMIT = int(os.environ.get("BENCH_MAX_GB", "8")) << 30  # address-space cap per run
REASONERS = os.path.join(ROOT, "../../")
BINS = {
    "pellet-rs": os.environ.get("PELLET_RS", os.path.join(ROOT, "target/release/pellet-rs")),
    "hermit-rs": os.environ.get("HERMIT_RS", os.path.join(REASONERS, "hermit-rs/target/release/hermit")),
    "rustdl": os.environ.get("RUSTDL", os.path.join(REASONERS, "rustdl/target/release/rustdl")),
}
SETS = {"corpus": ("corpus/manifest.json", "corpus/"), "bench": ("bench/manifest.json", "bench/")}


def command(tool, path, timeout):
    """The command line that classifies `path` with `tool`."""
    if tool == "pellet-rs":
        return [BINS[tool], "classify", path, "--format", "tsv", "--timeout", str(timeout)]
    if tool == "hermit-rs":
        return [BINS[tool], "-c", path]
    return [BINS[tool], "classify", path, "--pair-timeout-ms", "0"]


def gold_seconds(entry_id):
    """Pellet's classification seconds from `<id>.time`, or None."""
    try:
        line = open(os.path.join(DATA, "gold-standard", entry_id + ".time")).read().split()
        return float(line[2]) / 1000
    except (OSError, IndexError, ValueError):
        return None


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
    manifest_file, prefix = SETS[which]
    manifest = json.load(open(os.path.join(ROOT, manifest_file)))
    with_imports = set()
    with open(os.path.join(ROOT, "corpus/imports.lock.tsv")) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            with_imports.add(os.path.splitext(row["first_seen_in"])[0])
    extra = os.environ.get("BENCH_EXTRA", "").split()
    print("id\tbytes\tstatus\twall_s\tuser_s\tmax_rss_mb\tvs_gold\tgold_s", flush=True)
    for e in manifest["entries"]:
        if not e["id"].startswith(prefix):
            continue
        if args and not any(e["id"].startswith(prefix + a) or e["id"] == a for a in args):
            continue
        path = os.path.join(DATA, e["path"])
        name = e["id"].split("/", 1)[1]
        cmd = command(tool, path, timeout) + (extra if tool == "pellet-rs" else [])
        if tool == "pellet-rs" and name in with_imports:
            cmd += ["--catalog", os.path.join(DATA, "imports/catalog.xml")]
        # Not /tmp: that is RAM and the output of a big ontology is large.
        out = os.path.join(ROOT, "target", f"bench-{os.getpid()}.out") if tool == "pellet-rs" else os.devnull
        t0 = time.time()
        with open(out, "w") as fo:
            p = subprocess.Popen(cmd, stdout=fo, stderr=subprocess.DEVNULL,
                                 preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT)))
            killed = False
            while True:
                pid, st, ru = os.wait4(p.pid, os.WNOHANG)
                if pid:
                    break
                if time.time() - t0 > timeout + (30 if tool == "pellet-rs" else 0):
                    p.kill(); killed = True
                time.sleep(0.02)
        wall = time.time() - t0
        rc = -9 if killed else os.waitstatus_to_exitcode(st)
        status = "ok" if rc == 0 else "timeout" if rc in (4, -9) else f"error({rc})"
        gold = os.path.join(DATA, "gold-standard", e["id"] + ".tsv")
        cmp = "-"
        if status == "ok":
            if tool != "pellet-rs":
                pass  # the other tools print nothing comparable
            elif os.path.exists(gold):
                cmp = "same" if sorted(open(out)) == sorted(open(gold)) else "DIFF"
            else:
                status = "ok-no-gold"
        gold_s = gold_seconds(e["id"])
        gold_s = "-" if gold_s is None else f"{gold_s:.2f}"
        print(f"{e['id']}\t{os.path.getsize(path)}\t{status}\t{wall:.2f}\t{ru.ru_utime:.2f}\t"
              f"{ru.ru_maxrss/1024:.0f}\t{cmp}\t{gold_s}", flush=True)
        if out != os.devnull:
            os.remove(out)


main()
