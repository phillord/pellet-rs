#!/usr/bin/env python3
"""Random ontologies whose inverse axioms are often unobserved, for the cross-check of
src/kb/inverses.rs (TASK-301).

usage: random_inverse.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS]
Writes OUTDIR/inverse-NNN.ofn over classes C0..C4, roles r0..r4 and individuals i0..i2: mostly
existentials, minima and Self on the right of SubClassOf, universals as conjuncts there,
InverseObjectProperties, sub-roles (inverted or not), domains and ranges, disjoint and reflexive
properties and assertions, with a few of the things that observe an inverse (a universal or maximum
elsewhere, an existential on the left, functional, irreflexive, asymmetric and transitive properties,
chains, negative property assertions). Compare with `option_crosscheck.py inverse`.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 10
os.makedirs(out, exist_ok=True)

CLASSES = [":C%d" % i for i in range(5)]
ROLES = [":r%d" % i for i in range(5)]
INDIVIDUALS = [":i%d" % i for i in range(3)]


def cls():
    return rng.choice(CLASSES)


def name():
    return rng.choice(ROLES)


def role():
    r = name()
    return "ObjectInverseOf(%s)" % r if rng.randrange(4) == 0 else r


def positive(depth):
    """An expression that reads its roles positively where it stands positively."""
    k = rng.randrange(12)
    if depth == 0 or k < 3:
        return cls()
    if k < 7:
        return "ObjectSomeValuesFrom(%s %s)" % (role(), positive(depth - 1))
    if k == 7:
        return "ObjectMinCardinality(2 %s %s)" % (name(), positive(depth - 1))
    if k == 8:
        return "ObjectIntersectionOf(%s %s)" % (positive(depth - 1), positive(depth - 1))
    if k == 9:
        return "ObjectUnionOf(%s %s)" % (positive(depth - 1), positive(depth - 1))
    if k == 10:
        return "ObjectComplementOf(%s)" % cls()
    return rng.choice(["ObjectHasSelf(%s)" % name(), "ObjectOneOf(%s)" % rng.choice(INDIVIDUALS),
                       "ObjectHasValue(%s %s)" % (role(), rng.choice(INDIVIDUALS))])


def sup():
    """The right of a SubClassOf."""
    k = rng.randrange(10)
    if k < 6:
        return positive(2)
    universal = "ObjectAllValuesFrom(%s %s)" % (role(), positive(1))
    if k < 8:
        return universal
    if k == 8:
        return "ObjectIntersectionOf(%s %s)" % (universal, positive(2))
    return rng.choice(["ObjectUnionOf(%s %s)" % (universal, cls()),
                       "ObjectMaxCardinality(1 %s %s)" % (name(), cls()),
                       "ObjectAllValuesFrom(%s %s)" % (role(), universal)])


def axiom():
    k = rng.randrange(100)
    if k < 30:
        return "SubClassOf(%s %s)" % (cls(), sup())
    if k < 33:
        return "SubClassOf(%s %s)" % (positive(2), sup())
    if k < 35:
        return "EquivalentClasses(%s %s)" % (cls(), positive(2))
    if k < 38:
        return "DisjointClasses(%s %s)" % tuple(rng.sample(CLASSES, 2))
    if k < 52:
        return "InverseObjectProperties(%s %s)" % tuple(rng.sample(ROLES, 2))
    if k < 58:
        return "SubObjectPropertyOf(%s %s)" % (role(), role())
    if k < 63:
        return "ObjectPropertyDomain(%s %s)" % (role(), positive(1))
    if k < 68:
        return "ObjectPropertyRange(%s %s)" % (role(), positive(1))
    if k < 73:
        return "DisjointObjectProperties(%s %s)" % tuple(rng.sample(ROLES, 2))
    if k < 75:
        return "ReflexiveObjectProperty(%s)" % name()
    if k < 83:
        return "ObjectPropertyAssertion(%s %s %s)" % (name(), rng.choice(INDIVIDUALS), rng.choice(INDIVIDUALS))
    if k < 90:
        return "ClassAssertion(%s %s)" % (sup(), rng.choice(INDIVIDUALS))
    if k == 90:
        return "DifferentIndividuals(%s %s)" % tuple(rng.sample(INDIVIDUALS, 2))
    if k == 91:
        return "SameIndividual(%s %s)" % tuple(rng.sample(INDIVIDUALS, 2))
    if k == 92:
        return "NegativeObjectPropertyAssertion(%s %s %s)" % (name(), rng.choice(INDIVIDUALS), rng.choice(INDIVIDUALS))
    if k == 93:
        return "FunctionalObjectProperty(%s)" % role()
    if k == 94:
        return "IrreflexiveObjectProperty(%s)" % name()
    if k == 95:
        return "AsymmetricObjectProperty(%s)" % name()
    if k == 96:
        return "TransitiveObjectProperty(%s)" % name()
    if k == 97:
        r, s, t = rng.sample(ROLES, 3)
        return "SubObjectPropertyOf(ObjectPropertyChain(%s %s) %s)" % (r, s, t)
    return "SubClassOf(ObjectSomeValuesFrom(%s %s) %s)" % (role(), cls(), cls())


for n in range(count):
    lines = ["Prefix(:=<http://example.org/t#>)", "Ontology(<http://example.org/t>"]
    lines += ["Declaration(Class(%s))" % c for c in CLASSES]
    lines += ["Declaration(ObjectProperty(%s))" % r for r in ROLES]
    lines += ["Declaration(NamedIndividual(%s))" % i for i in INDIVIDUALS]
    lines.append("InverseObjectProperties(%s %s)" % tuple(rng.sample(ROLES, 2)))
    lines += [axiom() for _ in range(rng.randint(3, max_axioms))]
    lines.append(")")
    with open(os.path.join(out, "inverse-%03d.ofn" % n), "w") as f:
        f.write("\n".join(lines) + "\n")
