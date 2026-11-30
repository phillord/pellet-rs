#!/usr/bin/env python3
"""Random EL ontologies for cross-checking the EL classifier against Pellet (TASK-143, TASK-156).

usage: random_el.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS] [MODE]
Writes OUTDIR/el-NNN.ofn over classes C0..C4 and roles r0..r2. Class expressions are named classes,
ObjectIntersectionOf and ObjectSomeValuesFrom; the axioms are SubClassOf, EquivalentClasses,
DisjointClasses, SubObjectPropertyOf, role chains, TransitiveObjectProperty, ReflexiveObjectProperty,
ObjectPropertyDomain and ObjectPropertyRange. With MODE `inv` (TASK-203) the domains and ranges are
also over inverse roles, and chains and sub-roles are more common (the roles then have the domains
and ranges that src/kb/chain_implied.rs gives to the ends of chains); the files are not EL, so
`pellet-rs classify` uses the tableau (files inv-NNN). With MODE `top` (TASK-113) owl:topObjectProperty
is a fourth role, in restrictions, domains, ranges, sub-roles and chains (files top-NNN); Pellet's EL
classifier is wrong on these (docs/deviations.md), so compare the EL classifier with the tableau
(examples/tableau_classify.rs) instead: gold-standard/tableau_crosscheck.sh el top SEED COUNT does it. With MODE `chain3` (TASK-257) roles r0..r4, many chains of
two to four roles that share a two-role prefix (r0 o r1 <= c, r0 o r1 o r2 <= s, r0 o r1 o r3 <= t) and more sub-roles, to
exercise RoleChainCache's prefix stand-ins (files chain3-NNN; Pellet over-generalises on these). Compare with classify_crosscheck.sh (Pellet's
classification against `pellet-rs classify`), or with examples/tableau_classify.rs.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 100
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 7
mode = sys.argv[5] if len(sys.argv) > 5 else "el"
assert mode in ("el", "inv", "top", "chain3"), mode
inv = mode == "inv"
rng = random.Random(seed)
os.makedirs(out, exist_ok=True)
CLASSES = [":C%d" % i for i in range(5)]
ROLES = [":r%d" % i for i in range(3)]
if mode == "chain3":
    ROLES += [":r3", ":r4"]
    PREFIXES = [[rng.choice(ROLES), rng.choice(ROLES)] for _ in range(2)]
if mode == "top":
    ROLES.append("<http://www.w3.org/2002/07/owl#topObjectProperty>")


def expr(depth):
    k = rng.random()
    if depth == 0 or k < 0.4:
        return rng.choice(CLASSES)
    if k < 0.7:
        return "ObjectIntersectionOf(%s %s)" % (expr(depth - 1), expr(depth - 1))
    return "ObjectSomeValuesFrom(%s %s)" % (rng.choice(ROLES), expr(depth - 1))


def drole():
    r = rng.choice(ROLES)
    return "ObjectInverseOf(%s)" % r if inv and rng.randrange(3) == 0 else r


def axiom():
    k = rng.random()
    if mode == "chain3" and k < 0.45:
        if rng.random() < 0.25:
            return "SubObjectPropertyOf(%s %s)" % (rng.choice(ROLES), rng.choice(ROLES))
        tail = [rng.choice(ROLES) for _ in range(rng.choice([0, 1, 1, 2]))]
        return "SubObjectPropertyOf(ObjectPropertyChain(%s) %s)" % (
            " ".join(rng.choice(PREFIXES) + tail), rng.choice(ROLES))
    if inv and k < 0.3:
        k = 0.55 + 0.14 * rng.random()  # a sub-role or a chain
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
        return "ObjectPropertyDomain(%s %s)" % (drole(), expr(1))
    return "ObjectPropertyRange(%s %s)" % (drole(), expr(1))


for n in range(count):
    lines = ["Prefix(:=<http://example.org/t#>)", "Ontology(<http://example.org/t>"]
    lines += ["Declaration(Class(%s))" % c for c in CLASSES]
    lines += ["Declaration(ObjectProperty(%s))" % r for r in ROLES if r.startswith(":")]
    if mode == "chain3" and rng.random() < 0.6:
        # The shape that over-generalises: p o q <= c, p o q o t <= e, c2 <= c, and a path c2, t.
        p, q, t, c, c2, e = (rng.choice(ROLES) for _ in range(6))
        lines += ["SubObjectPropertyOf(ObjectPropertyChain(%s %s) %s)" % (p, q, c),
                  "SubObjectPropertyOf(ObjectPropertyChain(%s %s %s) %s)" % (p, q, t, e),
                  "SubObjectPropertyOf(%s %s)" % (c2, c),
                  "SubClassOf(:C0 ObjectSomeValuesFrom(%s :C1))" % c2,
                  "SubClassOf(:C1 ObjectSomeValuesFrom(%s :C2))" % t,
                  "EquivalentClasses(:C3 ObjectSomeValuesFrom(%s :C2))" % e]
    lines += [axiom() for _ in range(rng.randint(3, max_axioms))]
    lines.append(")")
    with open(os.path.join(out, "%s-%03d.ofn" % (mode, n)), "w") as f:
        f.write("\n".join(lines) + "\n")
