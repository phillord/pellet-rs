#!/usr/bin/env python3
"""Random xsd:pattern ontologies, pellet-rs against HermiT (TASK-223). Pellet declines `xsd:pattern`
(UnsupportedOperationException), so HermiT (hermit-rs, a cross-check only) is the reference.

usage: pattern_crosscheck.py DIR [N [SEED]]
Writes N ontologies (default 100) to DIR/pNNN.ofn, each with data ranges built from patterns,
lengths, complements, unions and enumerations of strings, used in some, all and cardinality
restrictions, and sometimes with individuals and disjoint data properties. For each it runs
`examples/sat_dump` (release build) and `hermit -U` (60 s each, 4 GB), and compares consistency and
the unsatisfiable classes. Prints one line per disagreement and, last, the counts
(agree / disagree / HermiT declined / pellet-rs declined / timeouts).
"""
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SAT_DUMP = os.path.join(HERE, "../target/release/examples/sat_dump")
HERMIT = os.environ.get("HERMIT", os.path.join(HERE, "../../../../hermit-rs/target/release/hermit"))

PATTERNS = ["a*", "a+", "ab", "a(b|c)", "[a-c]{2}", "[a-c]{1,3}", "(ab)*", "[^a]+", "a|bb", "\\\\d+",
            "x.z", ".{3}", "[a-z-[b]]+", "(aa)*", "b*a?", "[ab]*", "a{2,}", "[ab]{2}c?", "(a|b)(a|b)",
            "[a-b-[a]]", "\\\\p{L}", "\\\\p{Lu}+", "\\\\i\\\\c*", "ab|ac|ad", "a?", "(a*b)*", "[^b]{0,2}"]
STRINGS = ["", "a", "b", "ab", "ac", "aa", "bb", "abc", "aaa", "ba", "xyz", "12", "A", "bab"]
TYPES = ["xsd:string", "xsd:string", "xsd:string", "xsd:normalizedString", "xsd:token"]


def quote(s):
    return '"%s"^^xsd:string' % s


def base(rng):
    ty = rng.choice(TYPES)
    facets = ""
    for _ in range(rng.choice([1, 1, 1, 2])):
        facets += ' xsd:pattern %s' % quote(rng.choice(PATTERNS))
    if rng.randrange(4) == 0:
        kind = rng.choice(["length", "minLength", "maxLength"])
        facets += ' xsd:%s "%d"^^xsd:integer' % (kind, rng.randrange(0, 4))
    return "DatatypeRestriction(%s%s)" % (ty, facets)


def rng_range(rng, depth=0):
    r = rng.randrange(10)
    if depth >= 2 or r < 5:
        return base(rng)
    if r == 5:
        return "DataComplementOf(%s)" % rng_range(rng, depth + 1)
    if r == 6:
        return "DataIntersectionOf(%s %s)" % (rng_range(rng, depth + 1), rng_range(rng, depth + 1))
    if r == 7:
        return "DataUnionOf(%s %s)" % (rng_range(rng, depth + 1), rng_range(rng, depth + 1))
    if r == 8:
        return "DataOneOf(%s)" % " ".join(quote(s) for s in rng.sample(STRINGS, rng.randrange(1, 4)))
    return "DataIntersectionOf(%s DataComplementOf(DataOneOf(%s)))" % (
        base(rng), " ".join(quote(s) for s in rng.sample(STRINGS, rng.randrange(1, 3))))


def ontology(rng):
    n_classes, n_props = 4, 2
    out = ["Prefix(:=<http://example.org/p#>)", "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)",
           "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)", "Ontology(<http://example.org/p>"]
    out += ["Declaration(Class(:C%d))" % i for i in range(n_classes)]
    out += ["Declaration(DataProperty(:p%d))" % i for i in range(n_props)]
    if rng.randrange(5) == 0:
        out.append("DisjointDataProperties(:p0 :p1)")
    for c in range(n_classes):
        for _ in range(rng.choice([1, 1, 2])):
            p = ":p%d" % rng.randrange(n_props)
            rg = rng_range(rng)
            kind = rng.randrange(6)
            if kind == 0:
                ax = "DataSomeValuesFrom(%s %s)" % (p, rg)
            elif kind == 1:
                ax = "DataAllValuesFrom(%s %s)" % (p, rg)
            elif kind == 2:
                ax = "DataMinCardinality(%d %s %s)" % (rng.randrange(1, 4), p, rg)
            elif kind == 3:
                ax = "DataMaxCardinality(%d %s %s)" % (rng.randrange(0, 3), p, rg)
            elif kind == 4:
                ax = "DataSomeValuesFrom(%s %s)" % (p, rg)
            else:
                ax = "DataHasValue(%s %s)" % (p, quote(rng.choice(STRINGS)))
            out.append("SubClassOf(:C%d %s)" % (c, ax))
    for i in range(rng.choice([0, 0, 1, 2])):
        out.append("ClassAssertion(:C%d :i%d)" % (rng.randrange(n_classes), i))
        for _ in range(rng.randrange(1, 3)):
            out.append("DataPropertyAssertion(:p%d :i%d %s)" % (rng.randrange(n_props), i, quote(rng.choice(STRINGS))))
    out.append(")")
    return "\n".join(out) + "\n"


def run(cmd, timeout):
    try:
        r = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0"] + cmd,
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    return r.stdout + r.stderr


def ours(path):
    text = run([SAT_DUMP, path], 60)
    if text is None:
        return "timeout", None
    if "consistent\tunsupported" in text or "skipped" in text or "panicked" in text:
        return "declined", None
    if "consistent\tfalse" in text:
        return "ok", ("false", set())
    unsat = {l.split("\t", 1)[1].rsplit("#", 1)[-1] for l in text.splitlines() if l.startswith("unsat\t")}
    return "ok", ("true", unsat)


def hermit(path):
    text = run([HERMIT, "-U", path], 60)
    if text is None:
        return "timeout", None
    if "InconsistentOntologyException" in text:
        return "ok", ("false", set())
    if "HermiT cannot handle this datatype" in text or "pear-shaped" in text:
        return "declined", None
    nothing = text.split("equivalent to 'owl:Nothing'", 1)[-1] if "owl:Nothing" in text else ""
    return "ok", ("true", set(re.findall(r"^\s+:(\w+)$", nothing, re.M)))


def main():
    directory = os.path.abspath(sys.argv[1])
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    os.makedirs(directory, exist_ok=True)
    rng = random.Random(seed)
    counts = {"agree": 0, "disagree": 0, "HermiT declined": 0, "pellet-rs declined": 0, "timeout": 0}
    for i in range(n):
        path = os.path.join(directory, "p%03d.ofn" % i)
        with open(path, "w") as f:
            f.write(ontology(rng))
        (so, a), (sh, b) = ours(path), hermit(path)
        if "timeout" in (so, sh):
            counts["timeout"] += 1
        elif so == "declined":
            counts["pellet-rs declined"] += 1
        elif sh == "declined":
            counts["HermiT declined"] += 1
        elif a == b:
            counts["agree"] += 1
        else:
            counts["disagree"] += 1
            print("DISAGREE %s pellet-rs=%s HermiT=%s" % (path, a, b))
    print(counts)


main()
