#!/usr/bin/env python3
"""Shrink an ontology on which two sat_dump builds differ (TASK-215).

usage: reduce_diff.py OLD_SAT_DUMP NEW_SAT_DUMP FILE.ofn OUT.ofn
FILE.ofn has one axiom per line (random_alc.py writes them so). Axioms are dropped one at a time for
as long as the two builds' outputs still differ; the Prefix, Ontology and Declaration lines stay.
Prints the remaining axioms and writes the ontology to OUT.ofn. Every run is capped like those of
`option_crosscheck.py old-new` (4 GB, no swap, 10 s); set PELLET_LAZY_DOMAINS_MIN in the environment as
there. A run that fails or times out counts as an output of its own.
"""
import subprocess
import sys

old, new, src, out = sys.argv[1:5]
KEEP = ("Prefix", "Ontology", "Declaration", ")")


def run(binary):
    r = subprocess.run(
        ["timeout", "10", "systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G",
         "-p", "MemorySwapMax=0", binary, out],
        capture_output=True, text=True)
    return [l for l in r.stdout.splitlines() if not l.startswith("FILE")] + [str(r.returncode)]


lines = open(src).read().split("\n")
head = [l for l in lines if l.startswith(KEEP[:3])]
body = [l for l in lines if l and not l.startswith(KEEP)]


def differs(axioms):
    open(out, "w").write("\n".join(head + axioms + [")"]) + "\n")
    return run(old) != run(new)


assert differs(body), "the two builds agree on the whole file"
shrunk = True
while shrunk:
    shrunk = False
    for i in range(len(body)):
        rest = body[:i] + body[i + 1:]
        if differs(rest):
            body, shrunk = rest, True
            break
open(out, "w").write("\n".join(head + body + [")"]) + "\n")
print("\n".join(body))
