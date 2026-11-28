#!/usr/bin/env python3
"""Compare Pellet's justifications (ExplainBatch output) with `pellet-rs explain --all` (TASK-147).

usage: explain_compare.py PELLET_RS DIR [-v]
Reads DIR/explain-pellet.out, runs pellet-rs on each DIR/*.ofn target, and prints a summary and every difference.
Pellet's `glass` result is compared with pellet-rs's glass box and `black` with `--black-box`. Targets: every unsatisfiable
named class and every entailed pair of distinct named classes (as Pellet says), and, with the glass box only, every other
class and pair, to check pellet-rs does not explain what Pellet does not entail. Axioms are compared after sorting the
operands of the commutative operators (dropping repeated operands, which the OWL API's sets do, and a one-operand
intersection or union) and adding the Thing filler to unqualified number restrictions; Declarations are
left out. A justification set that differs is a finding: nothing is loosened, but each difference is classified:
  pellet-not-minimal  (and, if what is left after dropping them equals ours, "its minimal ones agree") Pellet gave a justification that contains another one (a defect of Pellet)
  pellet-error        Pellet threw or timed out
  pellet-empty        Pellet says the target is entailed but gives no justification
  rust-error          pellet-rs failed (exit code other than 0 and 5) or timed out
  entailment          one says entailed and the other not
  differs             both give minimal justifications, different sets
"""
import collections
import os
import re
import subprocess
import sys

COMMUTATIVE = {
    "ObjectIntersectionOf", "ObjectUnionOf", "ObjectOneOf", "EquivalentClasses", "DisjointClasses",
    "EquivalentObjectProperties", "DisjointObjectProperties", "InverseObjectProperties", "SameIndividual",
    "DifferentIndividuals", "EquivalentDataProperties", "DisjointDataProperties", "DataIntersectionOf",
    "DataUnionOf", "DataOneOf",
}
CARDINALITY = {"ObjectMinCardinality", "ObjectMaxCardinality", "ObjectExactCardinality"}
OWL = "<http://www.w3.org/2002/07/owl#"
THING = OWL + "Thing>"
NS = "http://example.org/t#"
TOKEN = re.compile(r"\s*(<[^>]*>|\"(?:[^\"\\]|\\.)*\"(?:\^\^\S+?|@\w+)?(?=[\s)])|[()]|[^\s()<\"]+)")


def parse_all(text):
    """The sequence of terms in text."""
    toks = TOKEN.findall(text)
    pos = 0

    def node():
        nonlocal pos
        head = toks[pos]
        pos += 1
        if pos < len(toks) and toks[pos] == "(":
            pos += 1
            args = []
            while toks[pos] != ")":
                args.append(node())
            pos += 1
            return (head, tuple(args))
        return head

    out = []
    while pos < len(toks):
        out.append(node())
    return out


def canon(t):
    if isinstance(t, str):
        return OWL + t[4:] + ">" if t.startswith("owl:") else t  # the OWL API abbreviates owl:Thing
    head, args = t
    head = "ObjectInverseOf" if head == "InverseOf" else head  # the OWL API's toString
    args = [canon(a) for a in args]
    if head in CARDINALITY and len(args) == 2:
        args.append(THING)
    if head in COMMUTATIVE:
        args = sorted(set(args), key=repr)  # the OWL API keeps the operands as a set
    if head in ("ObjectIntersectionOf", "ObjectUnionOf") and len(args) == 1:
        return args[0]  # and so Intersection(X X) is Intersection(X); the same class
    return (head, tuple(args))


def pretty(t):
    if isinstance(t, str):
        return t.replace(NS, "").replace(OWL, "owl:").strip("<>")
    return "%s(%s)" % (t[0], " ".join(pretty(a) for a in t[1]))


def axioms_of(text):
    """The canonical axioms of an OFN fragment or a list of OWL API toString lines: a frozenset of strings."""
    text = "\n".join(l for l in text.splitlines() if not l.startswith("Prefix("))
    terms = parse_all(text)
    if terms and terms[0][0] == "Ontology":
        terms = list(terms[0][1])
    return frozenset(pretty(canon(t)) for t in terms if t[0] != "Declaration")


def read_pellet(path):
    """{file: {"consistent": bool, "unsat": [C], "entailed": [(A, B)], "just": {(mode, target): [set of axiom lines] or error str}}}"""
    files, cur = {}, None
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "FILE":
            cur = files[f[1]] = {"consistent": None, "unsat": [], "entailed": [], "just": {}, "error": None}
        elif cur is None:
            continue
        elif f[0] == "consistent":
            cur["consistent"] = f[1] == "true"
        elif f[0] == "unsat":
            cur["unsat"].append(f[1])
        elif f[0] == "entailed":
            cur["entailed"].append((f[1], f[2]))
        elif f[0] == "justifications":
            cur["just"][(f[1], f[2])] = collections.defaultdict(list)
        elif f[0] == "axiom":
            cur["just"][(f[1], f[2])][int(f[3])].append(f[4])
        elif f[0] == "error":
            if f[1] == "load":
                cur["error"] = f[3]
            else:
                cur["just"][(f[1], f[2])] = f[3]
    return files


def run_rust(exe, ofn, target, black):
    kind, *names = target.split(" ")
    args = ["--unsatisfiable", names[0]] if kind == "unsat" else ["--subclass", names[0], names[1]]
    cmd = ["timeout", "30", "systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0",
           exe, "explain", ofn, "--all"] + (["--black-box"] if black else []) + args
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode == 5:
        return frozenset()
    if p.returncode != 0:
        return "exit %d: %s" % (p.returncode, " ".join(p.stderr.split())[:200])
    return frozenset(axioms_of(t) for t in re.split(r"^Justification \d+:\n", p.stdout, flags=re.M)[1:])


def short(target):
    return target.replace(NS, "")


def show(js):
    return "{" + ", ".join("[" + "; ".join(sorted(j)) + "]" for j in sorted(js, key=sorted)) + "}"


def main():
    exe, d = sys.argv[1], sys.argv[2]
    verbose = "-v" in sys.argv[3:]
    pellet = read_pellet(os.path.join(d, "explain-pellet.out"))
    stats = collections.Counter()
    for name in sorted(pellet):
        p = pellet[name]
        ofn = os.path.join(d, name)
        if p["error"] or p["consistent"] is not True:
            stats["skipped (error or inconsistent)"] += 1
            if p["error"]:
                print("%s: Pellet error: %s" % (name, p["error"]))
            continue
        classes = sorted(set(re.findall(r"Declaration\(Class\(:(\w+)\)\)", open(ofn).read())))
        iris = [NS + c for c in classes]
        entailed = set(p["entailed"])
        targets = ["unsat " + c for c in p["unsat"]] + ["sub %s %s" % ab for ab in sorted(entailed)]
        known = set(targets)
        extra = ["unsat " + c for c in iris if "unsat " + c not in known]
        extra += ["sub %s %s" % (a, b) for a in iris for b in iris if a != b and "sub %s %s" % (a, b) not in known]
        for mode in ("glass", "black"):
            for target in targets + (extra if mode == "glass" else []):
                stats["%s targets" % mode] += 1
                rust = run_rust(exe, ofn, target, mode == "black")
                pj = p["just"].get((mode, target), {})
                if isinstance(pj, str):
                    pj_set = pj
                else:
                    pj_set = frozenset(axioms_of("\n".join(v)) for v in pj.values())
                if isinstance(pj_set, str):
                    kind = "pellet-error: " + pj_set
                elif isinstance(rust, str):
                    kind = "rust-error"
                elif pj_set == rust:
                    stats["%s agree" % mode] += 1
                    continue
                elif not pj_set and target in known:
                    kind = "pellet-empty (entailed, no justification)"
                elif not pj_set or not rust:
                    kind = "entailment"
                elif any(a < b for a in pj_set for b in pj_set):
                    minimal = frozenset(a for a in pj_set if not any(b < a for b in pj_set))
                    kind = "pellet-not-minimal" + (" (its minimal ones agree)" if minimal == rust else "")
                else:
                    kind = "differs"
                stats["%s %s" % (mode, kind)] += 1
                print("%s %s %s: %s\n   pellet %s\n   rust   %s" % (name, mode, short(target), kind,
                      pj_set if isinstance(pj_set, str) else show(pj_set), rust if isinstance(rust, str) else show(rust)))
    print("\nsummary")
    for k in sorted(stats):
        print("  %-40s %d" % (k, stats[k]))


main()
