#!/usr/bin/env python3
"""Synthetic ontology with the GO pattern of TASK-191: a subclass tree of N classes, N/4 defined
classes `D EquivalentTo Y and (r some Z)` (Y an inner tree class, Z any tree class), and N/2
primitive classes `P SubClassOf Y and (r some Z)` that the defined classes subsume. One universal
restriction makes it non-EL, so the tableau classifies it. Usage: gen_defined_classes.py N [seed [INNER [NAMED]]] (INNER: the first tree classes the defined ones specialise; NAMED: how many named conjuncts each has, default 1) > out.ofn."""
import random
import sys

n = int(sys.argv[1])
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
roles = ["r0", "r1", "r2"]
named = int(sys.argv[4]) if len(sys.argv) > 4 else 1
inner = int(sys.argv[3]) if len(sys.argv) > 3 else max(4, n // 8)
out = ["Prefix(:=<http://example.org/t#>)", "Ontology(<http://example.org/t/defined>"]
out += [f"Declaration(ObjectProperty(:{r}))" for r in roles]
for i in range(n):
    out.append(f"Declaration(Class(:T{i}))")
for i in range(n // 4):
    out.append(f"Declaration(Class(:D{i}))")
for i in range(n // 2):
    out.append(f"Declaration(Class(:P{i}))")
for i in range(1, n):
    out.append(f"SubClassOf(:T{i} :T{(i - 1) // 3})")
for i in range(n // 4):
    out.append(
        f"EquivalentClasses(:D{i} ObjectIntersectionOf("
        + "".join(f":T{rng.randrange(inner)} " for _ in range(named))
        + f"ObjectSomeValuesFrom(:{rng.choice(roles)} :T{rng.randrange(n)})))"
    )
for i in range(n // 2):
    out.append(
        f"SubClassOf(:P{i} ObjectIntersectionOf(:T{rng.randrange(inner, n)} "
        f"ObjectSomeValuesFrom(:{rng.choice(roles)} :T{rng.randrange(n)})))"
    )
out.append(f"SubClassOf(:T{n - 1} ObjectAllValuesFrom(:r0 :T0))")
out.append(")")
print("\n".join(out))
