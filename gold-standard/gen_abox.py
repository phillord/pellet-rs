#!/usr/bin/env python3
"""A synthetic ABox ontology for timing the individual queries (TASK-166).

usage: gen_abox.py OUT.ofn [N] [SEED] [unique]
N individuals i0..i{N-1} (default 1000), a tree of 40 primitive classes C0..C39 (the parent of
Ci is C((i-1)/3)), with the siblings of C1's children disjoint, and the roles r, s (s below r) and f (functional).
Each individual is asserted a leaf class and one or two r or s edges to near neighbours, so the
individuals are linked (the model shortcut and the partition tests are in play) but a class
expression such as `some(r, C5)` is not settled by a named-class label. One individual in ten
has two f edges, so the two targets are entailed the same.
With `unique` all the individuals are asserted different (and the f edges are left out, which would
merge two of them): the unique-name case, where nearly every pair is entailed different.
Used by examples/abox_bench.rs.
"""
import random
import sys

out = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
unique = len(sys.argv) > 4 and sys.argv[4] == "unique"
K = 40
lines = ["Prefix(:=<http://example.org/gen#>)", "Ontology(<http://example.org/gen>"]
for i in range(1, K):
    lines.append(f"SubClassOf(:C{i} :C{(i - 1) // 3})")
# the children of C1 (C4, C5, C6) and of C2 (C7, C8, C9) are pairwise disjoint
for parent in (1, 2, 3):
    kids = [3 * parent + j + 1 for j in range(3)]
    lines.append("DisjointClasses(" + " ".join(f":C{k}" for k in kids) + ")")
lines += ["SubObjectPropertyOf(:s :r)", "FunctionalObjectProperty(:f)", "ObjectPropertyRange(:r :C0)"]
leaves = list(range(13, K))
leaf = [rng.choice(leaves) for _ in range(n)]
for i in range(0, n, 10):
    # the two f targets are entailed the same, so they must not get disjoint classes
    leaf[(i + 2) % n] = leaf[(i + 1) % n]
for i in range(n):
    lines.append(f"ClassAssertion(:C{leaf[i]} :i{i})")
    for _ in range(rng.choice((1, 2))):
        j = (i + rng.randint(1, 25)) % n
        lines.append(f"ObjectPropertyAssertion(:{rng.choice('rs')} :i{i} :i{j})")
    if i % 10 == 0 and not unique:
        a, b = (i + 1) % n, (i + 2) % n
        lines.append(f"ObjectPropertyAssertion(:f :i{i} :i{a})")
        lines.append(f"ObjectPropertyAssertion(:f :i{i} :i{b})")
if unique:
    lines.append("DifferentIndividuals(" + " ".join(f":i{i}" for i in range(n)) + ")")
lines.append(")")
open(out, "w").write("\n".join(lines) + "\n")
