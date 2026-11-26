#!/usr/bin/env python3
"""Random EL ontologies for cross-checking the EL classifier against Pellet (TASK-143, TASK-156).

usage: random_el.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS]
Writes OUTDIR/el-NNN.ofn over classes C0..C4 and roles r0..r2. Class expressions are named classes,
ObjectIntersectionOf and ObjectSomeValuesFrom; the axioms are SubClassOf, EquivalentClasses,
DisjointClasses, SubObjectPropertyOf, role chains, TransitiveObjectProperty, ReflexiveObjectProperty,
ObjectPropertyDomain and ObjectPropertyRange. Compare with classify_crosscheck.sh (Pellet's
classification against `pellet-rs classify`), or with examples/tableau_classify.rs.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 100
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 7
rng = random.Random(seed)
os.makedirs(out, exist_ok=True)
CLASSES = [":C%d" % i for i in range(5)]
ROLES = [":r%d" % i for i in range(3)]


def expr(depth):
    k = rng.random()
    if depth == 0 or k < 0.4:
        return rng.choice(CLASSES)
    if k < 0.7:
        return "ObjectIntersectionOf(%s %s)" % (expr(depth - 1), expr(depth - 1))
    return "ObjectSomeValuesFrom(%s %s)" % (rng.choice(ROLES), expr(depth - 1))


def axiom():
    k = rng.random()
    if k < 0.35:
        return "SubClassOf(%s %s)" % (expr(2), expr(2))
    if k < 0.45:
        return "EquivalentClasses(%s %s)" % (expr(2), expr(2))
    if k < 0.52:
        return "DisjointClasses(%s %s)" % (expr(2), expr(1))
    if k < 0.62:
        return "SubObjectPropertyOf(%s %s)" % (rng.choice(ROLES), rng.choice(ROLES))
    if k < 0.69:
        return "SubObjectPropertyOf(ObjectPropertyChain(%s %s) %s)" % tuple(rng.choice(ROLES) for _ in range(3))
    if k < 0.74:
        return "TransitiveObjectProperty(%s)" % rng.choice(ROLES)
    if k < 0.82:
        return "ReflexiveObjectProperty(%s)" % rng.choice(ROLES)
    if k < 0.91:
        return "ObjectPropertyDomain(%s %s)" % (rng.choice(ROLES), expr(1))
    return "ObjectPropertyRange(%s %s)" % (rng.choice(ROLES), expr(1))


for n in range(count):
    lines = ["Prefix(:=<http://example.org/t#>)", "Ontology(<http://example.org/t>"]
    lines += ["Declaration(Class(%s))" % c for c in CLASSES]
    lines += ["Declaration(ObjectProperty(%s))" % r for r in ROLES]
    lines += [axiom() for _ in range(rng.randint(3, max_axioms))]
    lines.append(")")
    with open(os.path.join(out, "el-%03d.ofn" % n), "w") as f:
        f.write("\n".join(lines) + "\n")
