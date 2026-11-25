#!/usr/bin/env python3
"""Random property hierarchies for cross-checking `pellet-rs properties` against Pellet (TASK-27).

usage: random_properties.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS]
Writes OUTDIR/prop-NNN.ofn: object properties r0..r3 and data properties d0..d2 with random
SubObjectPropertyOf (roles inverted or not), EquivalentObjectProperties, InverseObjectProperties,
SymmetricObjectProperty, TransitiveObjectProperty, domains and ranges (named classes or
existentials over r0..r3, inverted or not), SubDataPropertyOf, EquivalentDataProperties, DataPropertyDomain, the built-in top
and bottom object properties (in role hierarchy axioms only: pellet-rs declines them in
restrictions, and its top-role domains differ from Pellet's, TASK-113), and SubClassOf over classes C0..C3. Then run properties_crosscheck.sh.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 100
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 8
os.makedirs(out, exist_ok=True)

TOP = "<http://www.w3.org/2002/07/owl#topObjectProperty>"
BOTTOM = "<http://www.w3.org/2002/07/owl#bottomObjectProperty>"


def role(plain=False, built_in=True):
    n = rng.randrange(20)
    if n == 0 and not plain and built_in:
        return TOP
    if n == 1 and not plain and built_in:
        return BOTTOM
    r = ":r%d" % rng.randrange(4)
    return "ObjectInverseOf(%s)" % r if not plain and rng.randrange(3) == 0 else r


def data():
    return ":d%d" % rng.randrange(3)


def cls():
    c = ":C%d" % rng.randrange(4)
    if rng.randrange(4) == 0:
        return "ObjectSomeValuesFrom(%s %s)" % (role(built_in=False), ":C%d" % rng.randrange(4))
    return c


def axiom():
    k = rng.randrange(12)
    if k <= 2:
        return "SubObjectPropertyOf(%s %s)" % (role(), role())
    if k == 3:
        return "EquivalentObjectProperties(%s %s)" % (role(), role())
    if k == 4:
        return "InverseObjectProperties(%s %s)" % (role(True), role(True))
    if k == 5:
        return rng.choice(["SymmetricObjectProperty", "TransitiveObjectProperty"]) + "(%s)" % role(True)
    if k == 6:
        return "ObjectPropertyDomain(%s %s)" % (role(built_in=False), cls())
    if k == 7:
        return "ObjectPropertyRange(%s %s)" % (role(built_in=False), cls())
    if k == 8:
        return "SubClassOf(%s %s)" % (cls(), cls())
    if k == 9:
        return "SubDataPropertyOf(%s %s)" % (data(), data())
    if k == 10:
        return "EquivalentDataProperties(%s %s)" % (data(), data())
    return "DataPropertyDomain(%s %s)" % (data(), cls())


decls = (
    ["Declaration(Class(:C%d))" % i for i in range(4)]
    + ["Declaration(ObjectProperty(:r%d))" % i for i in range(4)]
    + ["Declaration(DataProperty(:d%d))" % i for i in range(3)]
)
for i in range(count):
    axioms = [axiom() for _ in range(rng.randrange(1, max_axioms + 1))]
    with open("%s/prop-%03d.ofn" % (out, i), "w") as f:
        f.write("Prefix(:=<http://e.org/>)\nOntology(<http://e.org/o%d>\n" % i)
        f.write("\n".join(decls + axioms) + "\n)\n")
