#!/usr/bin/env python3
"""Random ALC ontologies for cross-checking the tableau against the gold standard (TASK-68).

usage: random_alc.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS]
MAX_AXIOMS (default 7) raises the axiom count, which makes unsatisfiable classes more common.
Writes OUTDIR/alc-NNN.ofn: TBox and role axioms only (SubClassOf, EquivalentClasses,
DisjointClasses, SubObjectPropertyOf, ObjectPropertyDomain, ObjectPropertyRange) over classes
C0..C4 and roles r0, r1, with ALC class expressions, cyclic definitions included.
Then compare `oracle`-style: SatBatch.java (Pellet) against examples/sat_dump.rs (pellet-rs).
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 7
os.makedirs(out, exist_ok=True)


def pair(depth):
    """Two different operands: the OWL API collapses a repeated operand, and Pellet then drops
    DisjointClasses(C, C) where the OWL specification makes C unsatisfiable."""
    while True:
        a, b = cls(depth), cls(depth)
        if a != b:
            return a, b


def cls(depth):
    k = rng.randrange(10 if depth else 3)
    if k < 3:
        return ":C%d" % rng.randrange(5)
    if k == 3:
        return "ObjectComplementOf(%s)" % cls(depth - 1)
    if k in (4, 5):
        return "ObjectIntersectionOf(%s %s)" % pair(depth - 1)
    if k == 6:
        return "ObjectUnionOf(%s %s)" % pair(depth - 1)
    role = ":r%d" % rng.randrange(2)
    name = "ObjectSomeValuesFrom" if k in (7, 8) else "ObjectAllValuesFrom"
    return "%s(%s %s)" % (name, role, cls(depth - 1))


for n in range(count):
    axioms = []
    for _ in range(rng.randrange(2, max_axioms)):
        k = rng.randrange(12)
        if k < 7:
            axioms.append("SubClassOf(%s %s)" % (cls(2), cls(2)))
        elif k < 9:
            axioms.append("EquivalentClasses(:C%d %s)" % (rng.randrange(5), cls(2)))
        elif k == 9:
            axioms.append("DisjointClasses(%s %s)" % pair(1))
        elif k == 10:
            axioms.append("SubObjectPropertyOf(:r0 :r1)")
        else:
            kind = rng.choice(["Domain", "Range"])
            axioms.append("ObjectProperty%s(:r%d %s)" % (kind, rng.randrange(2), cls(1)))
    decls = ["Declaration(Class(:C%d))" % i for i in range(5)]
    decls += ["Declaration(ObjectProperty(:r%d))" % i for i in range(2)]
    with open(os.path.join(out, "alc-%03d.ofn" % n), "w") as f:
        f.write("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t%d>\n" % n)
        f.write("\n".join(decls + axioms) + "\n)\n")
