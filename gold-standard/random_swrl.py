#!/usr/bin/env python3
"""Random ontologies with DL-safe SWRL rules, for cross-checking the rules against Pellet (TASK-33).

usage: random_swrl.py OUTDIR [COUNT] [SEED] [MODE]
MODE is `plain` (default), `data` (data properties d0, d1 with string values, and rules with data property atoms over a variable value, TASK-370), `nominal`, `ignored` (some rules have a sameAs atom in the body or a head variable not in the body: Pellet ignores such a rule, as do we, TASK-205), `multihead` (rules with two head atoms) or `abox` (no differentFrom in a body, for the
individual and classification cross-checks `abox_crosscheck.sh` and `classify_crosscheck.sh`: Pellet matches such an atom against
asserted differences only, so it misses what the rule entails, `swrl-repros/pellet-differentfrom-unasserted-consistent.ofn`; the
consistency cross-check is not affected). Writes OUTDIR/swrl-NNN.ofn (`nominal-NNN`, `multihead-NNN`, `abox-NNN` for the others): classes C0..C4, simple roles r0, r1, a transitive role t, individuals i0..i3,
a few TBox, role and ABox axioms (including defined classes, so that some class atoms are not
primitive) and one to three rules. Rule atoms are named or complex class atoms, role atoms
over r0, r1 and t (never inverted: Pellet drops those), differentFrom in bodies and sameAs,
differentFrom, roles and classes in heads, with individuals as arguments now and then. Head
variables are always in the body. The cross-check (`sat_crosscheck.sh OUTDIR`) compares
consistency and the unsatisfiable classes; with MODE nominal the ontology also has a nominal,
so Pellet applies the rules to concept satisfiability as well.
"""
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 100
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
mode = sys.argv[4] if len(sys.argv) > 4 else "plain"
os.makedirs(out, exist_ok=True)

CLASSES = [f":C{i}" for i in range(5)]
ROLES = [":r0", ":r1", ":t"]
INDS = [f":i{i}" for i in range(4)]
DATA_ROLES = [":d0", ":d1"]
VALUES = ['"a"', '"b"', '"c"']
VARS = ["x", "y", "z"]


def cls(depth=0):
    r = rng.random()
    if depth > 1 or r < 0.55:
        return rng.choice(CLASSES)
    if r < 0.7:
        return f"ObjectComplementOf({cls(depth + 1)})"
    if r < 0.8:
        return f"ObjectIntersectionOf({cls(depth + 1)} {cls(depth + 1)})"
    if r < 0.88:
        return f"ObjectUnionOf({cls(depth + 1)} {cls(depth + 1)})"
    if r < 0.96:
        return f"ObjectSomeValuesFrom({rng.choice(ROLES)} {cls(depth + 1)})"
    return f"ObjectAllValuesFrom({rng.choice(ROLES)} {cls(depth + 1)})"


def iarg(vars_):
    if rng.random() < 0.15:
        return rng.choice(INDS)
    return f"Variable(:{rng.choice(vars_)})"


def pair(vars_, constants=True):
    """Two different arguments. Pellet misjoins an atom that repeats a variable (`differentFrom(x, x)`
    fires for any asserted difference, and two `r(x, x)` atoms match one reflexive edge), so the
    generator never repeats one; the repros are in `swrl-repros/`."""
    while True:
        a, b = iarg(vars_), iarg(vars_)
        if a != b and (constants or ("Variable" in a and "Variable" in b)):
            return a, b


def body_atom(vars_):
    r = rng.random()
    if r < 0.45:
        return f"ClassAtom({rng.choice(CLASSES)} {iarg(vars_)})"
    if r < 0.55:
        return f"ClassAtom({cls(1)} {iarg(vars_)})"
    if mode == "ignored" and rng.random() < 0.15:
        return "SameIndividualAtom(%s %s)" % pair(vars_, constants=False)
    if r < 0.9 or mode == "abox":
        return "ObjectPropertyAtom(%s %s %s)" % ((rng.choice(ROLES),) + pair(vars_))
    # Pellet ignores an individual argument of differentFrom in a body (any asserted difference
    # matches), so a body atom has variables only.
    return "DifferentIndividualsAtom(%s %s)" % pair(vars_, constants=False)


def head_atom(vars_):
    r = rng.random()
    if r < 0.5:
        return f"ClassAtom({rng.choice(CLASSES) if rng.random() < 0.8 else cls(1)} {iarg(vars_)})"
    if r < 0.75:
        return "ObjectPropertyAtom(%s %s %s)" % ((rng.choice(ROLES[:2]),) + pair(vars_))
    if r < 0.88:
        return "SameIndividualAtom(%s %s)" % pair(vars_)
    return "DifferentIndividualsAtom(%s %s)" % pair(vars_)


def rule():
    body = [body_atom(VARS) for _ in range(rng.randint(1, 3))]
    used = {v for a in body for v in VARS if f"Variable(:{v})" in a}
    if not used:
        body.append(f"ClassAtom({rng.choice(CLASSES)} Variable(:x))")
        used = {"x"}
    if mode == "data":
        # Data atoms over a variable value: a body atom or two (they may share the value), and a
        # head atom that copies a value or has a constant.
        dvars = ["v", "w"]
        for _ in range(rng.randint(1, 2)):
            body.append("DataPropertyAtom(%s Variable(:%s) Variable(:%s))" % (rng.choice(DATA_ROLES), rng.choice(sorted(used)), rng.choice(dvars)))
    # A rule with two head atoms is a conjunction; Pellet turns it into a weaker disjunction when
    # the body is not all known, so only MODE multihead has them.
    heads = [0, 1, 1, 1, 2] if mode == "multihead" else [0, 1, 1, 1]
    head = [head_atom(sorted(used)) for _ in range(rng.choice(heads))]
    if mode == "data" and rng.random() < 0.5:
        bound = sorted({v for a in body for v in dvars if f"Variable(:{v})" in a})
        value = f"Variable(:{rng.choice(bound)})" if bound and rng.random() < 0.7 else rng.choice(VALUES)
        head.append("DataPropertyAtom(%s Variable(:%s) %s)" % (rng.choice(DATA_ROLES), rng.choice(sorted(used)), value))
    if mode == "ignored" and rng.random() < 0.2:
        head.append(f"ClassAtom({rng.choice(CLASSES)} Variable(:{rng.choice(sorted(set(VARS) - used) or VARS)}))")
    return f"DLSafeRule(Body({' '.join(body)}) Head({' '.join(head)}))"


def axioms():
    ax = []
    for _ in range(rng.randint(1, 4)):
        k = rng.random()
        if k < 0.5:
            ax.append(f"SubClassOf({cls()} {cls()})")
        elif k < 0.7:
            a, b = rng.sample(CLASSES, 2)
            ax.append(f"DisjointClasses({a} {b})")
        elif k < 0.85:
            ax.append(f"EquivalentClasses({rng.choice(CLASSES)} {cls()})")
        else:
            ax.append(f"SubClassOf({rng.choice(CLASSES)} ObjectSomeValuesFrom({rng.choice(ROLES)} {rng.choice(CLASSES)}))")
    if rng.random() < 0.3:
        ax.append("SubObjectPropertyOf(:r0 :r1)")
    if rng.random() < 0.15:
        ax.append("FunctionalObjectProperty(:r1)")
    ax.append("TransitiveObjectProperty(:t)")
    if mode == "data":
        for _ in range(rng.randint(2, 5)):
            ax.append(f"DataPropertyAssertion({rng.choice(DATA_ROLES)} {rng.choice(INDS)} {rng.choice(VALUES)})")
        if rng.random() < 0.3:
            ax.append(f"FunctionalDataProperty({rng.choice(DATA_ROLES)})")
        if rng.random() < 0.2:
            ax.append("SubDataPropertyOf(:d0 :d1)")
    if mode == "nominal":
        ax.append(f"SubClassOf({rng.choice(CLASSES)} ObjectOneOf({rng.choice(INDS)}))")
    for _ in range(rng.randint(2, 6)):
        k = rng.random()
        if k < 0.5:
            ax.append(f"ClassAssertion({cls(1)} {rng.choice(INDS)})")
        elif k < 0.9:
            ax.append(f"ObjectPropertyAssertion({rng.choice(ROLES)} {rng.choice(INDS)} {rng.choice(INDS)})")
        elif k < 0.95:
            ax.append(f"DifferentIndividuals({' '.join(rng.sample(INDS, 2))})")
        else:
            ax.append(f"SameIndividual({' '.join(rng.sample(INDS, 2))})")
    for _ in range(rng.randint(1, 3)):
        ax.append(rule())
    return ax


prefix = "swrl" if mode == "plain" else mode
for n in range(count):
    decl = [f"Declaration(Class({c}))" for c in CLASSES]
    decl += [f"Declaration(ObjectProperty({r}))" for r in ROLES]
    decl += [f"Declaration(NamedIndividual({i}))" for i in INDS]
    if mode == "data":
        decl += [f"Declaration(DataProperty({d}))" for d in DATA_ROLES]
    body = "\n".join(decl + axioms())
    with open(os.path.join(out, f"{prefix}-{n:03d}.ofn"), "w") as f:
        f.write(f"Prefix(:=<http://example.org/rs#>)\nOntology(<http://example.org/rs>\n{body}\n)\n")
