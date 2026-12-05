#!/usr/bin/env python3
"""Random ontologies for cross-checking the lazy rules (TASK-276, src/kb/lazy.rs).

usage: random_lazy.py OUTDIR [COUNT] [SEED] [AXIOMS] [MODE]
Writes OUTDIR/MODE-NNN.ofn over classes C0..C5 and roles r0..r3 (and q, which only has successors). The axioms are mostly the ones
the rules are made from, with `some(r, X)` on the left: `EquivalentClasses(A (B and some(r, X)))`
beside a `SubClassOf(A ..)` (so that it splits), `SubClassOf((B and some(r, X)) C)` and
`SubClassOf(some(r, X) C)`; with existentials that build paths, and universals, unions,
complements and disjointness to make some of it clash. The role axioms are mostly transitivity and
sub-roles. MODE `lazy` (default) adds inverses (InverseObjectProperties, ObjectInverseOf,
SymmetricObjectProperty); `lazyn` has number restrictions and functional roles instead (the lazy
rules are off with both); `lazyo` is `lazy` with nominals, individuals and assertions.

Compare with gold-standard/lazy_crosscheck.sh (lazy against eager and uncached), or with Pellet:
`PELLET_LAZY_DOMAINS_MIN=1 SAT_DUMP_SUBS=1 gold-standard/sat_crosscheck.sh OUTDIR`.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
size = int(sys.argv[4]) if len(sys.argv) > 4 else 14
mode = sys.argv[5] if len(sys.argv) > 5 else "lazy"
assert mode in ("lazy", "lazyn", "lazyo"), mode
inverses = mode != "lazyn"
rng = random.Random(seed)
os.makedirs(out, exist_ok=True)
CLASSES = [":C%d" % i for i in range(6)]
ROLES = [":r%d" % i for i in range(4)]
INDIVIDUALS = [":i%d" % i for i in range(3)]


def name():
    return rng.choice(CLASSES)


def role():
    r = rng.choice(ROLES)
    return "ObjectInverseOf(%s)" % r if inverses and rng.randrange(6) == 0 else r


def some(filler=None):
    return "ObjectSomeValuesFrom(%s %s)" % (role(), filler or name())


def left():
    """A conjunction with one or two existentials, as a left side."""
    parts = [name()] + [some() for _ in range(rng.choice([1, 1, 1, 2]))]
    return "ObjectIntersectionOf(%s)" % " ".join(parts)


def right(depth=1):
    k = rng.randrange(16)
    if k < 4:
        return name()
    if k < 8:
        return some(right(depth - 1) if depth else None)
    if k == 8:
        return "ObjectComplementOf(%s)" % name()
    if k == 9:
        return "ObjectUnionOf(%s %s)" % (name(), right(0))
    if k == 10:
        return "ObjectAllValuesFrom(%s %s)" % (role(), right(0))
    if k == 11:
        return "ObjectIntersectionOf(%s %s)" % (name(), some())
    if k == 12:
        return "owl:Nothing" if rng.randrange(3) == 0 else "ObjectAllValuesFrom(%s ObjectComplementOf(%s))" % (role(), name())
    if k == 13 and mode == "lazyn":
        return "Object%sCardinality(%d %s %s)" % (rng.choice(["Min", "Max"]), rng.randrange(3), rng.choice(ROLES), name())
    if k == 13 and mode == "lazyo":
        return "ObjectHasValue(%s %s)" % (role(), rng.choice(INDIVIDUALS))
    if k == 14 and mode == "lazyo":
        return "ObjectOneOf(%s)" % rng.choice(INDIVIDUALS)
    if k == 15:
        return "ObjectHasSelf(%s)" % rng.choice(ROLES[2:])
    return some()


def class_axioms():
    k = rng.randrange(23)
    if k < 3:
        a = name()
        return ["EquivalentClasses(%s %s)" % (a, left()), "SubClassOf(%s %s)" % (a, right())]
    if k < 6:
        return ["SubClassOf(%s %s)" % (left(), right())]
    if k < 8:
        return ["SubClassOf(%s %s)" % (some(), right())]
    if k < 15:
        return ["SubClassOf(%s %s)" % (name(), some())]
    if k < 19:
        return ["SubClassOf(%s %s)" % (name(), right())]
    if k > 19:
        # Over a role nothing waits on, so that the successor is answered from the cached
        # models of the two names, merged.
        return ["SubClassOf(%s ObjectSomeValuesFrom(:q ObjectIntersectionOf(%s %s)))" % (name(), name(), name())]
    return ["DisjointClasses(%s %s)" % tuple(rng.sample(CLASSES, 2))]


def role_axiom():
    r = rng.choice(ROLES[:2])
    k = rng.randrange(20)
    if k < 6:
        return "TransitiveObjectProperty(%s)" % r
    if k < 12:
        return "SubObjectPropertyOf(%s %s)" % (role(), role())
    if k == 12:
        a, b = rng.sample(ROLES, 2)
        return "InverseObjectProperties(%s %s)" % (a, b) if inverses else "FunctionalObjectProperty(%s)" % ROLES[3]
    if k == 13:
        if inverses:
            return "SymmetricObjectProperty(%s)" % rng.choice(ROLES)
        return "FunctionalObjectProperty(%s)" % rng.choice(ROLES[2:])
    if k == 14:
        return "ReflexiveObjectProperty(%s)" % rng.choice(ROLES[2:])
    if k == 15:
        return "ObjectPropertyDomain(%s %s)" % (role(), right(0))
    if k == 16:
        return "ObjectPropertyRange(%s %s)" % (role(), right(0))
    if k == 17:
        # A chain that is no transitivity: its super-role cannot be waited on.
        return "SubObjectPropertyOf(ObjectPropertyChain(%s %s) :r3)" % (rng.choice(ROLES[:3]), rng.choice(ROLES[:3]))
    return "SubObjectPropertyOf(%s %s)" % tuple(rng.sample(ROLES, 2))


def assertion():
    k = rng.randrange(4)
    if k == 0:
        return "ClassAssertion(%s %s)" % (right(), rng.choice(INDIVIDUALS))
    if k == 3:
        return "DifferentIndividuals(%s %s)" % tuple(rng.sample(INDIVIDUALS, 2))
    return "ObjectPropertyAssertion(%s %s %s)" % (rng.choice(ROLES), rng.choice(INDIVIDUALS), rng.choice(INDIVIDUALS))


for n in range(count):
    axioms = []
    for _ in range(rng.randrange(2, 6)):
        axioms.append(role_axiom())
    while len(axioms) < size:
        axioms += class_axioms()
    if mode == "lazyo":
        axioms += [assertion() for _ in range(rng.randrange(1, 5))]
    decls = ["Declaration(Class(%s))" % c for c in CLASSES]
    decls += ["Declaration(ObjectProperty(%s))" % r for r in ROLES + [":q"]]
    if mode == "lazyo":
        decls += ["Declaration(NamedIndividual(%s))" % i for i in INDIVIDUALS]
    with open("%s/%s-%03d.ofn" % (out, mode, n), "w") as f:
        f.write("Prefix(:=<http://e.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n")
        f.write("Ontology(<http://e.org/%s-%d-%d>\n%s\n)\n" % (mode, seed, n, "\n".join(decls + axioms)))
