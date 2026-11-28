#!/usr/bin/env python3
"""Synthetic ontology with the GO pattern of TASK-188 at scale: N axioms
`ObjectSomeValuesFrom(r X) SubClassOf Y` over 3 roles (absorbed as role domains), a subclass
hierarchy over X and over Y, and classes that have `r` edges to X classes. Usage:
gen_domain_gci.py N [seed] > out.ofn. Classes: N X-classes, N/4 Y-classes, N/2 plain classes."""
import random
import sys

n = int(sys.argv[1])
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
roles = ["r0", "r1", "r2"]
nx, ny, nc = n, max(4, n // 4), max(4, n // 2)
out = ["Prefix(:=<http://example.org/t#>)", "Ontology(<http://example.org/t/domain-gci>"]
for r in roles:
    out.append(f"Declaration(ObjectProperty(:{r}))")
for kind, count in (("X", nx), ("Y", ny), ("C", nc)):
    for i in range(count):
        out.append(f"Declaration(Class(:{kind}{i}))")
out.append("SubObjectPropertyOf(:r1 :r0)")
for kind, count in (("X", nx), ("Y", ny), ("C", nc)):
    for i in range(1, count):
        out.append(f"SubClassOf(:{kind}{i} :{kind}{(i - 1) // 3})")
for i in range(n):
    r = roles[i % 3]
    out.append(f"SubClassOf(ObjectSomeValuesFrom(:{r} :X{rng.randrange(nx)}) :Y{rng.randrange(ny)})")
for i in range(nc):
    for _ in range(2):
        out.append(f"SubClassOf(:C{i} ObjectSomeValuesFrom(:{rng.choice(roles)} :X{rng.randrange(nx)}))")
# One universal restriction makes the ontology non-EL, so the tableau decides it.
for i in range(0, nc, 20):
    out.append(f"SubClassOf(:C{i} ObjectAllValuesFrom(:r0 :Y{rng.randrange(ny)}))")
out.append(")")
print("\n".join(out))
