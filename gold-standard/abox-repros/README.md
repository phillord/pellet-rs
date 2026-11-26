# ABox and nominal Pellet defects (TASK-72, TASK-157)

Found by comparing pellet-rs with Pellet on random SHOIQ ontologies (`gold-standard/abox_crosscheck.sh`,
`classify_crosscheck.sh`). In each, the premises entail pellet-rs's answer; Pellet's is wrong or incomplete.
Nothing here has been posted upstream.

- `disjoint-with-complement.ofn`: `DisjointClasses(C2 ObjectComplementOf(C3))` entails `C2 SubClassOf C3`;
  Pellet's taxonomy omits it.
- `shoiq-027.ofn`: `C1 = ObjectExactCardinality(3 r0 {i0})` is unsatisfiable (one nominal cannot be three fillers);
  Pellet reports C1 satisfiable.
- `shoiq-037.ofn`: `i1` and `i2` are the same, so `ObjectMaxCardinality(3 r1 {i1 i0})` always holds and
  `owl:Thing SubClassOf C3`; Pellet misses it (nominal cardinality over a one-of).
- `shoiq-155.ofn`: `i2` is a `C3` and a `C2`, and `C2 SubClassOf C3`; Pellet's direct types (`getTypes(i2, direct)`)
  list `C3` above `C2`, which is not a direct type.
- `shoiq-168.ofn`: Pellet's `getDifferentIndividuals(i1)` contains `i1` itself (and i2, which is the same as i1).
