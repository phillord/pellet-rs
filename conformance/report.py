#!/usr/bin/env -S python3 -I
"""Aggregate results/*.tsv (and hermit-rs's own results) into the tables of RESULTS.md (stdout).

Main scope = the W3C DL test set: DIRECT semantics, satisfies the DL profile, status Approved or
Proposed. Everything else (extra credit, no status, tests outside DL) is summarised separately.
Usage: report.py [RESULTS_DIR]   (default results/, the committed copy)
"""
import csv, collections, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results")
ORDER = ["pellet", "hermit", "factpp", "jfact", "elk", "rustdl", "whelk",
         "rustdl-lib", "whelk-lib"]
COLS = ["PASS", "FAIL", "UNSUPPORTED", "PARSE_ERROR", "TIMEOUT", "MEMORY_LIMIT", "ERROR"]


def load(r):
    p = os.path.join(D, r + ".tsv")
    return list(csv.DictReader(open(p), delimiter="\t")) if os.path.exists(p) else None


def in_main(x):
    return (x["result"] != "OUT_OF_SCOPE" and x["status"] in ("APPROVED", "PROPOSED")
            and "DL" in x["profiles"].split(","))


def counts(rows):
    c = collections.Counter(x["result"] for x in rows)
    return [c.get(k, 0) for k in COLS]


def wall(r):
    p = os.path.join(D, r + ".wall")
    return open(p).read().strip() if os.path.exists(p) else "?"


def table(head, rows):
    print("| " + " | ".join(head) + " |")
    print("|" + "---|" * len(head))
    for r in rows:
        print("| " + " | ".join(str(c) for c in r) + " |")
    print()


data = {r: load(r) for r in ORDER}
data = {r: v for r, v in data.items() if v}

print("### Main scope (DIRECT, DL, Approved/Proposed), one result per test\n")
table(["reasoner", "tests"] + COLS + ["wall s"],
      [[r, len([x for x in v if in_main(x)])] + counts([x for x in v if in_main(x)]) + [wall(r)]
       for r, v in data.items()])

print("### By profile (main scope; a test counts in every profile it satisfies; pass / total)\n")
profs = ["EL", "QL", "RL"]
rows = []
for r, v in data.items():
    m = [x for x in v if in_main(x)]
    cells = []
    for p in profs:
        s = [x for x in m if p in x["profiles"].split(",")]
        cells.append("%d / %d" % (sum(x["result"] == "PASS" for x in s), len(s)))
    s = [x for x in m if not set(x["profiles"].split(",")) & set(profs)]
    cells.append("%d / %d" % (sum(x["result"] == "PASS" for x in s), len(s)))
    rows.append([r] + cells)
table(["reasoner"] + profs + ["DL only"], rows)

print("### By test kind (main scope; pass / total)\n")
kinds = ["consistency", "inconsistency", "entailment", "non-entailment"]
rows = []
for r, v in data.items():
    m = [x for x in v if in_main(x)]
    rows.append([r] + ["%d / %d" % (sum(x["result"] == "PASS" for x in m if x["kind"] == k),
                                     len([x for x in m if x["kind"] == k])) for k in kinds])
table(["reasoner"] + kinds, rows)

print("### Outside the main scope (extra credit, no status, not DL), all tests that were run\n")
table(["reasoner", "tests"] + COLS,
      [[r, len([x for x in v if not in_main(x) and x["result"] != "OUT_OF_SCOPE"])]
       + counts([x for x in v if not in_main(x)]) for r, v in data.items()])

print("### Non-passing tests in the main scope\n")
for r, v in data.items():
    bad = [x for x in v if in_main(x) and x["result"] != "PASS"]
    print("**%s** (%d)\n" % (r, len(bad)))
    if r in ("elk", "rustdl", "whelk", "rustdl-lib", "whelk-lib") and len(bad) > 40:
        by = collections.Counter(x["result"] for x in bad)
        print("%d non-passing tests, too many to list here (%s); see `results/%s.tsv`.\n"
              % (len(bad), ", ".join("%d %s" % (n, k) for k, n in sorted(by.items())), r))
        continue
    for x in sorted(bad, key=lambda x: x["id"]):
        print("- `%s` (%s, %s) %s %s" % (x["id"], x["kind"], x["profiles"], x["result"], x["detail"][:90]))
    print()
