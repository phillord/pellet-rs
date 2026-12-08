#!/usr/bin/env -S python3 -I
"""Run the exported W3C tests (export.sh) against reasoners run as one process per test:
rustdl, whelk (their command lines), rustdl-lib, whelk-lib (their library APIs).

Usage: run_cli.py REASONER [TIMEOUT_S] [ID_SUBSTRING]
Writes data/results/REASONER.tsv in the same columns as run_java.sh, and REASONER.wall.

Both CLIs only answer named-class questions, so the adapter is deliberately thin:
  consistency / inconsistency:  rustdl `consistent`; whelk: inconsistent iff owl:Thing is
                                subsumed by owl:Nothing in its subsumption table.
  (non-)entailment:             only when every conclusion axiom is a SubClassOf or
                                EquivalentClasses between named classes (manifest `concl`);
                                otherwise UNSUPPORTED. An inconsistent premise entails everything.

The *-lib reasoners are the adapters of lib-adapters/ (build them with lib-adapters/build.sh):
any conclusion, one process, timeout and memory cap per test. They also run the premises recovered by
export_failed.py (manifest export `recovered:ofn`), which the command lines are not given.
"""
import os, resource, subprocess, sys, time, csv

HERE = os.path.dirname(os.path.abspath(__file__))


def find_root(start):
    """The `reasoners/` directory: the nearest ancestor of `start` that holds `pellet-rs/`
    (worktrees are `pellet-rs/main` and `pellet-rs/feature/NAME`)."""
    d = start
    while not os.path.isdir(os.path.join(d, "pellet-rs")):
        if os.path.dirname(d) == d:
            raise SystemExit("cannot find the reasoners/ directory above %s" % start)
        d = os.path.dirname(d)
    return d


ROOT = find_root(HERE)
BIN = {
    "rustdl": os.environ.get("RUSTDL", os.path.join(ROOT, "rustdl/target/release/rustdl")),
    "whelk": os.environ.get("WHELK", os.path.join(ROOT, "whelk-rs/master/target/release/whelk")),
}
LIB = {
    r + "-lib": os.path.join(HERE, "lib-adapters", r, "target", "release", "adapter-" + r)
    for r in ("rustdl", "whelk")
}
# What a library adapter prints, and the kind of test each verdict passes.
VERDICTS = {
    "consistent": "consistency", "inconsistent": "inconsistency",
    "entailed": "entailment", "not-entailed": "non-entailment",
}
THING = "http://www.w3.org/2002/07/owl#Thing"
NOTHING = "http://www.w3.org/2002/07/owl#Nothing"


# Per reasoner process, below the cap on the whole run, so that one test cannot take the run down.
MEMORY_LIMIT = 3 << 30


class Unsupported(Exception):
    pass


class OutOfMemory(Exception):
    pass


def limit_memory():
    resource.setrlimit(resource.RLIMIT_DATA, (MEMORY_LIMIT, MEMORY_LIMIT))


def run(cmd, timeout):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                       preexec_fn=limit_memory)
    if p.returncode != 0:
        if "memory allocation" in p.stderr:
            raise OutOfMemory("data segment limit of %d GiB" % (MEMORY_LIMIT >> 30))
        raise RuntimeError((p.stderr.strip().splitlines() or ["exit %d" % p.returncode])[-1][:160])
    return p.stdout


def rustdl_consistent(d, t):
    out = run([BIN["rustdl"], "consistent", d + "/premise.ofn"], t).strip().splitlines()[-1]
    if out not in ("consistent", "inconsistent"):
        raise RuntimeError("unexpected output: " + out)
    return out == "consistent"


def rustdl_subclass(d, a, b, t):
    out = run([BIN["rustdl"], "subclass", d + "/premise.ofn", a, b], t).strip().splitlines()[-1]
    return out == "yes"


def whelk_table(d, t):
    out = run([BIN["whelk"], "-i", d + "/premise.owl", "--subsumptions", "--include-tautologies",
               "--include-owl-thing"], t)
    return {tuple(l.split("\t")) for l in out.splitlines() if "\t" in l}


def check_lib(reasoner, kind, d, t):
    """Returns (passed, what the reasoner says it ignored)."""
    *notes, out = run([LIB[reasoner], d, kind], t).strip().splitlines()
    if out.startswith("unsupported "):
        raise Unsupported(out[len("unsupported "):])
    if out not in VERDICTS:
        raise RuntimeError("unexpected output: " + out)
    return VERDICTS[out] == kind, "; ".join(notes).replace("\t", " ")


def check(reasoner, kind, d, concl, t):
    """Returns (whether the verdict matches what the test expects, detail for the results)."""
    if reasoner in LIB:
        return check_lib(reasoner, kind, d, t)
    if reasoner == "rustdl":
        consistent = rustdl_consistent(d, t)
        entails = lambda a, b: a == b or b == THING or a == NOTHING or rustdl_subclass(d, a, b, t)
    else:
        table = whelk_table(d, t)
        consistent = (THING, NOTHING) not in table
        entails = lambda a, b: a == b or b == THING or a == NOTHING or (a, b) in table
    if kind in ("consistency", "inconsistency"):
        return consistent == (kind == "consistency"), ""
    if concl == "OTHER":
        raise Unsupported("conclusion beyond named-class subsumption")
    entailed = not consistent or all(
        entails(*p.split("<")) for p in concl.split(";") if p)
    return entailed == (kind == "entailment"), ""


def main():
    reasoner = sys.argv[1]
    timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 30
    only = sys.argv[3] if len(sys.argv) > 3 else ""
    exp = os.path.join(HERE, "data", "export")
    res = os.path.join(HERE, "data", "results")
    os.makedirs(res, exist_ok=True)
    start = time.time()
    with open(os.path.join(exp, "manifest.tsv")) as f, \
            open(os.path.join(res, reasoner + ".tsv"), "w") as out:
        out.write("id\tkind\tstatus\tsemantics\tprofiles\treasoner\tresult\tms\tdetail\n")
        for row in csv.DictReader(f, delimiter="\t"):
            if only not in row["id"]:
                continue
            t0 = time.time()
            detail = ""
            if not (row["export"] == "ok"
                    or reasoner in LIB and row["export"].startswith("recovered:")):
                result, detail = "PARSE_ERROR", row["export"]
            else:
                try:
                    ok, detail = check(reasoner, row["kind"], os.path.join(exp, row["dir"]), row["concl"], timeout)
                    result = "PASS" if ok else "FAIL"
                except Unsupported as e:
                    result, detail = "UNSUPPORTED", str(e)
                except OutOfMemory as e:
                    result, detail = "MEMORY_LIMIT", str(e)
                except subprocess.TimeoutExpired:
                    result = "TIMEOUT"
                except Exception as e:
                    msg = str(e)
                    result = "PARSE_ERROR" if "parse" in msg.lower() else "ERROR"
                    # The results are committed, so name files relative to the repository.
                    detail = msg.replace("\t", " ").replace(os.path.dirname(HERE) + os.sep, "")
            ms = int((time.time() - t0) * 1000)
            out.write("\t".join([row["id"], row["kind"], row["status"], "DIRECT", row["profiles"],
                                 reasoner, result, str(ms), detail]) + "\n")
            out.flush()
    with open(os.path.join(res, reasoner + ".wall"), "w") as w:
        w.write("%d\n" % (time.time() - start))


main()
