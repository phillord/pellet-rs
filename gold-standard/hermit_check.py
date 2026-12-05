#!/usr/bin/env python3
"""Third opinion for the ontologies where Pellet and the tableau differ (TASK-69).

usage: hermit_check.py [--all] DIR [HERMIT]
With `--all`, every ontology is put to HermiT, not only those where the two differ: for the modes where
Pellet misses what the tableau finds, so that agreeing with Pellet says nothing (`finkey`, `pigkey`; TASK-290).
Reads DIR/pellet.out and DIR/rust.out (written by sat_crosscheck.sh), and for each ontology whose
two answers differ runs HermiT (hermit-rs, by default $HERMIT, else hermit-rs/target/release/hermit
beside a directory above this one; `-U` lists the unsatisfiable classes; 60 s) and says which of the two it agrees with, or `HermiT declined` when it refuses a datatype
(outside the OWL 2 datatype map: gYear, date, duration and the like; TASK-234). Pellet's timeouts and
errors are the usual reason to ask. Prints one line per ontology and, last, the counts.
"""
import os
import re
import subprocess
import sys


def read(path):
    """file -> ("consistent", {unsat classes}) or ("error", message), as printed by SatBatch."""
    out, cur = {}, None
    for line in open(path):
        key, _, rest = line.rstrip("\n").partition("\t")
        if key == "FILE":
            cur = out.setdefault(rest, {"consistent": None, "unsat": set(), "error": None})
        elif key == "consistent":
            cur["consistent"] = rest
        elif key == "unsat":
            cur["unsat"].add(rest.rsplit("#", 1)[-1])
        elif key == "error":
            cur["error"] = rest
    return out


def hermit(binary, path):
    try:
        run = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0",
                              binary, "-U", path], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return {"consistent": None, "unsat": set(), "error": "timeout"}
    text = run.stdout + run.stderr
    if "HermiT cannot handle this datatype" in text:
        return {"consistent": None, "unsat": set(), "error": "declined"}
    if "InconsistentOntologyException" in text:  # also printed under "pear-shaped": test it first (TASK-262)
        return {"consistent": "false", "unsat": set(), "error": None}
    if "It all went pear-shaped" in text:  # not OWL 2 DL (irregular or non-simple role), as `forced` files are
        return {"consistent": None, "unsat": set(), "error": "declined"}
    nothing = text.split("equivalent to 'owl:Nothing'", 1)[-1] if "owl:Nothing" in text else ""
    unsat = set(re.findall(r"^\s+:(\w+)$", nothing, re.M))
    return {"consistent": "true", "unsat": unsat, "error": None}


def same(a, b):
    return a["error"] is None and b["error"] is None and a["consistent"] == b["consistent"] \
        and (a["consistent"] == "false" or a["unsat"] == b["unsat"])


def find_hermit():
    """$HERMIT, else the hermit-rs build beside the first directory above this script that has one."""
    d = os.path.dirname(os.path.realpath(__file__))
    while os.path.dirname(d) != d:
        d = os.path.dirname(d)
        binary = os.path.join(d, "hermit-rs/target/release/hermit")
        if os.environ.get("HERMIT") or os.path.exists(binary):
            return os.environ.get("HERMIT") or binary
    sys.exit("hermit_check.py: no HermiT; build hermit-rs or set $HERMIT")


args = sys.argv[1:]
every = args[:1] == ["--all"]
args = args[every:]
directory = os.path.abspath(args[0])
binary = args[1] if len(args) > 1 else find_hermit()
pellet, rust = read(os.path.join(directory, "pellet.out")), read(os.path.join(directory, "rust.out"))
counts = {"agrees with the tableau": 0, "agrees with Pellet": 0, "agrees with neither": 0,
          "HermiT declined": 0, "timeout": 0}
for name in sorted(rust):
    p = pellet.get(name, {"consistent": None, "unsat": set(), "error": "missing"})
    if same(p, rust[name]) and not every:
        continue
    h = hermit(binary, os.path.join(directory, name))
    verdict = "HermiT declined" if h["error"] == "declined" else "timeout" if h["error"] else "agrees with the tableau" if same(h, rust[name]) else \
        "agrees with Pellet" if same(h, p) else "agrees with neither"
    counts[verdict] += 1
    if every and verdict == "agrees with the tableau":
        continue
    print("%s: Pellet %s; %s" % (name, p["error"] or ("agrees" if same(p, rust[name]) else "differs"),
                                  verdict if verdict == "HermiT declined" else "HermiT " + verdict))
print(counts)
