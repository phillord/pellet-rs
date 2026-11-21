# W3C OWL 2 conformance baseline: results

Run 2026-11-21 on this machine. Versions: Java Pellet 2.4.0-SNAPSHOT (commit `4c7d16b`, OWL API 4.1.4);
HermiT 1.4.3.456 (OWL API 4.5.6); ELK 0.6.0; hermit-rs `f108d31`; rustdl `1cacc54` (0.4.17);
whelk-rs master `a1f7e54`. Timeout 30 s per test (hermit-rs: 15 s). Test source and method:
[README.md](README.md).

## Headline

The main scope is the one HermiT's and Pellet's own suites use for DL reasoners: DIRECT semantics,
DL species, status Approved or Proposed (271 tests here; hermit-rs counts 359 runs because it also
runs the consistency check of each entailment test).

- **Java Pellet does not pass the suite**: 262 of 271 pass; 5 wrong answers, 2 unsupported, 2 harness
  parse errors (below). Pellet's own `OWLWGTestCase` is `@Ignore("Failing tests")` upstream.
- **HermiT (Java)**: 267 of 271; 2 timeouts, 2 harness parse errors; no wrong answers.
- **hermit-rs**: 359 of 359 runs pass (own harness; checked by running it, not taken from its docs).
- **ELK** (EL only): 49 of 66 EL-profile tests; it is not a DL reasoner, so the rest is expected.
- **rustdl**: 142 of 271, but 82 are `UNSUPPORTED` by the CLI adapter (conclusions other than
  named-class subsumption); **whelk-rs**: 86 of 271, same adapter limits, plus it cannot detect
  inconsistency except through `owl:Thing` subsumed by `owl:Nothing`. These two are baselines of what a
  thin command-line adapter can do, not verdicts on the reasoners: a real harness needs the library API.

### Main scope (DIRECT, DL, Approved/Proposed), one result per test

| reasoner | tests | PASS | FAIL | UNSUPPORTED | PARSE_ERROR | TIMEOUT | ERROR | wall s |
|---|---|---|---|---|---|---|---|---|
| pellet | 271 | 262 | 5 | 2 | 2 | 0 | 0 | 224 |
| hermit | 271 | 267 | 0 | 0 | 2 | 2 | 0 | 580 |
| elk | 271 | 123 | 146 | 0 | 2 | 0 | 0 | 9 |
| rustdl | 271 | 142 | 41 | 82 | 4 | 0 | 2 | 219 |
| whelk | 271 | 86 | 99 | 82 | 4 | 0 | 0 | 0 |

### By profile (main scope; a test counts in every profile it satisfies; pass / total)

| reasoner | EL | QL | RL | DL only |
|---|---|---|---|---|
| pellet | 65 / 66 | 44 / 45 | 69 / 71 | 175 / 182 |
| hermit | 66 / 66 | 45 / 45 | 71 / 71 | 178 / 182 |
| elk | 49 / 66 | 36 / 45 | 42 / 71 | 69 / 182 |
| rustdl | 33 / 66 | 27 / 45 | 38 / 71 | 99 / 182 |
| whelk | 26 / 66 | 22 / 45 | 26 / 71 | 57 / 182 |

### By test kind (main scope; pass / total)

| reasoner | consistency | inconsistency | entailment | non-entailment |
|---|---|---|---|---|
| pellet | 82 / 85 | 97 / 98 | 74 / 79 | 9 / 9 |
| hermit | 83 / 85 | 98 / 98 | 78 / 79 | 8 / 9 |
| elk | 83 / 85 | 5 / 98 | 26 / 79 | 9 / 9 |
| rustdl | 82 / 85 | 56 / 98 | 3 / 79 | 1 / 9 |
| whelk | 82 / 85 | 1 / 98 | 2 / 79 | 1 / 9 |

### Outside the main scope (extra credit, no status, not DL), all tests that were run

| reasoner | tests | PASS | FAIL | UNSUPPORTED | PARSE_ERROR | TIMEOUT | ERROR |
|---|---|---|---|---|---|---|---|
| pellet | 206 | 159 | 38 | 0 | 0 | 7 | 2 |
| hermit | 206 | 148 | 38 | 0 | 0 | 16 | 4 |
| elk | 206 | 138 | 67 | 0 | 0 | 0 | 1 |
| rustdl | 206 | 54 | 18 | 120 | 1 | 4 | 9 |
| whelk | 206 | 42 | 36 | 122 | 1 | 0 | 5 |

### Non-passing tests in the main scope

**pellet** (9)

- `Inconsistent String Pattern with Disjoint Dataproperties` (inconsistency, DL) UNSUPPORTED UnsupportedOperationException: null
- `New-Feature-DisjointDataProperties-002` (entailment, DL,QL,RL) FAIL 
- `New-Feature-ObjectPropertyChain-BJP-002` (entailment, DL,EL,RL) UNSUPPORTED UnsupportedOperationException: Unsupported entailment query: SubObjectPropertyOf(ObjectPro
- `Qualified-cardinality-restricted-int` (entailment, DL) FAIL 
- `WebOnt-Class-005-direct` (entailment, DL) FAIL 
- `WebOnt-Restriction-005-direct` (entailment, DL) FAIL 
- `WebOnt-miscellaneous-001` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-002` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-202` (consistency, DL) FAIL 

**hermit** (4)

- `WebOnt-description-logic-208` (entailment, DL) TIMEOUT 
- `WebOnt-description-logic-209` (non-entailment, DL) TIMEOUT 
- `WebOnt-miscellaneous-001` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-002` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex

**elk** (148)

148 non-passing tests, too many to list here (146 FAIL, 2 PARSE_ERROR); see `results/elk.tsv`.

**rustdl** (129)

129 non-passing tests, too many to list here (2 ERROR, 41 FAIL, 4 PARSE_ERROR, 82 UNSUPPORTED); see `results/rustdl.tsv`.

**whelk** (185)

185 non-passing tests, too many to list here (99 FAIL, 4 PARSE_ERROR, 82 UNSUPPORTED); see `results/whelk.tsv`.


## Pellet failures and decisions (follow Pellet, or follow the test)

Pellet (Java) is the ground truth for stage 2 (BioPortal cross-check), the W3C tests are the stage 1
gate. Default adopted here: **follow the test** in stage 1 (a failing test proves non-conformance) and
record the case in pellet-rs known failures only while it is not fixed; where a test is itself in
doubt, the case is flagged for Phil. Per case (premise and conclusion inspected in `data/export/`):

| test | Pellet result | analysis | decision |
|---|---|---|---|
| `New-Feature-DisjointDataProperties-002` | not entailed | premise: three disjoint data properties with the same value on three individuals; conclusion `DifferentIndividuals`. Entailed under direct semantics (equal individuals would violate the disjointness). Pellet is incomplete here | follow the test; known failure until fixed |
| `Qualified-cardinality-restricted-int` | not entailed | `A ⊑ =3 dp.int[1..3]`, `a:A` entails `dp(a,1),dp(a,2),dp(a,3)`; the test is right, Pellet's datatype counting is not | follow the test |
| `WebOnt-Class-005-direct`, `WebOnt-Restriction-005-direct` | not entailed | the tests state that Direct Semantics allows conclusion URIs absent from the premise (`c ⊔ ¬c` is a tautology). The OWL API wrapper (`isEntailed`) treats the fresh class as not entailed; probably the wrapper, not the core | follow the test (pellet-rs has no OWL API layer to inherit this) |
| `WebOnt-miscellaneous-202` | inconsistent | two `rdf:XMLLiteral` values that differ only in attribute order are equal after canonicalisation, so the functional property is satisfied; Pellet does not canonicalise | follow the test; low priority (XMLLiteral is rarely used, not in EL) |
| `Inconsistent String Pattern with Disjoint Dataproperties` | UnsupportedOperationException | `pattern` facet with disjoint data properties not supported | follow the test; known failure; not in EL |
| `New-Feature-ObjectPropertyChain-BJP-002` | UnsupportedOperationException | Pellet's OWL API `isEntailed` cannot answer `SubObjectPropertyOf` with a chain; the core may | follow the test; EL relevant (chains are in EL) so this one matters |
| `WebOnt-miscellaneous-001`, `-002` | PARSE_ERROR | OWL API `OWLOntologyRenameException`: the premise has the same ontology IRI as one of its imports (the Wine ontology). Hits HermiT too; a harness limitation, so not a reasoner failure | rerun with a harness that handles this when pellet-rs has its own loader; expected consistent |

Outside the main scope (extra credit, no status, tests not in DL) Pellet times out on seven tests and
fails 38 more; these are not gate cases (see `results/pellet.tsv`) and are not decided here.

## Notes for the plan

- Pellet and HermiT both pass 260 of the 271 main-scope tests, so those are safe stage 1 targets. The failing
  tests above are the pellet-rs known-failures starting list (`known_failures.tsv`).
- Wall-clock (feeds TASK-77): the whole suite is cheap. Pellet 224 s and HermiT 580 s are almost all
  30 s timeouts (7 and about 16 outside the main scope, plus 2 for HermiT inside it); a shorter limit
  would cut this proportionally. hermit-rs: 9.6 s run (plus a 29 s release build). ELK 9 s.
- Differences between this harness and HermiT's: an inconsistent premise entails everything (as in
  HermiT's harness); the verdict for an entailment test is the entailment answer only (Pellet's
  `owlwg` runner also runs a consistency check of the premise).
- The `profiles` column uses the W3C metadata. 164 of the 485 tests satisfy no profile (OWL Full
  only); those with DIRECT semantics were run and are in the "outside" table.
