#!/usr/bin/env python3
"""Benchmark pellet-rs over the BioPortal corpus (TASK-31).

Usage: bench/run_bench.py [--timeout SECS] [--jobs-env ...] [ID_PREFIX ...] > results.tsv

For every `corpus/` manifest entry whose id starts with one of the prefixes (all if none), runs
`pellet-rs classify --format tsv` as a child (one at a time, never overlapping other heavy jobs),
and prints one TSV row per ontology:
  id  bytes  status  wall_s  user_s  max_rss_mb  vs_gold
status: ok | timeout | error(rc) | no-gold-standard. vs_gold: same | DIFF | - (compared with
corpus/data/gold-standard/<id>.tsv as sorted line sets). Ontologies that declare imports are
loaded with the offline catalog. Env: PELLET_RS (binary, default target/release/pellet-rs),
BENCH_MAX_GB (address-space cap, default 8), BENCH_EXTRA (extra CLI args, e.g. "--no-caches").
"""
import csv, json, os, resource, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "corpus/data")
LIMIT = int(os.environ.get("BENCH_MAX_GB", "8")) << 30  # address-space cap per run
BIN = os.environ.get("PELLET_RS", os.path.join(ROOT, "target/release/pellet-rs"))


def main():
    args = sys.argv[1:]
    timeout = 60.0
    if args[:1] == ["--timeout"]:
        timeout = float(args[1]); args = args[2:]
    manifest = json.load(open(os.path.join(ROOT, "corpus/manifest.json")))
    with_imports = set()
    with open(os.path.join(ROOT, "corpus/imports.lock.tsv")) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            with_imports.add(os.path.splitext(row["first_seen_in"])[0])
    extra = os.environ.get("BENCH_EXTRA", "").split()
    print("id\tbytes\tstatus\twall_s\tuser_s\tmax_rss_mb\tvs_gold", flush=True)
    for e in manifest["entries"]:
        if not e["id"].startswith("corpus/"):
            continue
        if args and not any(e["id"].startswith("corpus/" + a) or e["id"] == a for a in args):
            continue
        path = os.path.join(DATA, e["path"])
        name = e["id"].split("/", 1)[1]
        cmd = [BIN, "classify", path, "--format", "tsv", "--timeout", str(timeout)] + extra
        if name in with_imports:
            cmd += ["--catalog", os.path.join(DATA, "imports/catalog.xml")]
        out = os.path.join("/tmp", f"bench-{os.getpid()}.out")
        t0 = time.time()
        with open(out, "w") as fo:
            p = subprocess.Popen(cmd, stdout=fo, stderr=subprocess.DEVNULL,
                                 preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT)))
            killed = False
            while True:
                pid, st, ru = os.wait4(p.pid, os.WNOHANG)
                if pid:
                    break
                if time.time() - t0 > timeout + 30:
                    p.kill(); killed = True
                time.sleep(0.02)
        wall = time.time() - t0
        rc = -9 if killed else os.waitstatus_to_exitcode(st)
        status = "ok" if rc == 0 else "timeout" if rc in (4, -9) else f"error({rc})"
        gold = os.path.join(DATA, "gold-standard", e["id"] + ".tsv")
        cmp = "-"
        if status == "ok":
            if os.path.exists(gold):
                cmp = "same" if sorted(open(out)) == sorted(open(gold)) else "DIFF"
            else:
                status = "ok-no-gold"
        print(f"{e['id']}\t{os.path.getsize(path)}\t{status}\t{wall:.2f}\t{ru.ru_utime:.2f}\t{ru.ru_maxrss/1024:.0f}\t{cmp}", flush=True)
        os.remove(out)


main()
