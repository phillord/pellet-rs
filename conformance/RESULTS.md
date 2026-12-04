# W3C OWL 2 conformance baseline: results

Run 2026-11-21 on this machine. Versions: Java Pellet 2.4.0-SNAPSHOT (commit `4c7d16b`, OWL API 4.1.4);
HermiT 1.4.3.456 (OWL API 4.5.6); ELK 0.6.0; hermit-rs `f108d31`; rustdl `1cacc54` (0.4.17);
whelk-rs master `a1f7e54`; FaCT++ 1.7.0-SNAPSHOT (commit `650a50c`, OWL API 4.3.1), JFact 4.0.4 (added by TASK-80, 2026-11-21). Timeout 30 s per test (hermit-rs: 15 s). Test source and method:
[README.md](README.md).

## Headline

The main scope is the one HermiT's and Pellet's own suites use for DL reasoners: DIRECT semantics,
DL species, status Approved or Proposed (271 tests here; hermit-rs counts 359 runs because it also
runs the consistency check of each entailment test).

- **Java Pellet does not pass the suite**: 262 of 271 pass; 5 wrong answers, 2 unsupported, 2 harness
  parse errors (below). Pellet's own `OWLWGTestCase` is `@Ignore("Failing tests")` upstream.
- **HermiT (Java)**: 267 of 271; 2 timeouts, 2 harness parse errors; no wrong answers.
- **hermit-rs**: 359 of 359 runs pass (own harness; checked by running it, not taken from its docs).
- **FaCT++** (native kernel via OWL API 4.3.1): 237 of 271 pass; 10 wrong answers, 2 harness parse errors (the same
  two as Pellet and HermiT), 1 memory limit (`WebOnt-description-logic-661`), 21 errors, almost all
  `ReasonerInternalException` for features FaCT++ does not implement: `HasKey` (7 tests), `owl:rational` (3),
  datatypes such as `xsd:unsignedInt`/`nonPositiveInteger` (5), the `pattern` facet, and blank-node individuals in
  the conclusion (3). Disagreement with Pellet on a test is not automatically a Pellet bug. **JFact**: 245 of 271;
  13 wrong answers, 1 timeout, 10 errors (mostly `HasKey` on data properties). On the main scope neither matches
  Pellet or HermiT; both are cross-checks only. Memory: FaCT++ exhausts a 3 GB cgroup cap on four
  `WebOnt-description-logic-` tests (661 in the main scope; 663, 664 and 909 outside it), and an uncapped run is
  the likely cause of an out-of-memory kill of the whole machine (12.7 GB) on 2026-11-21. JFact and HermiT never hit the cap.
- **ELK** (EL only): 49 of 66 EL-profile tests; it is not a DL reasoner, so the rest is expected.
- **rustdl**: 142 of 271, but 82 are `UNSUPPORTED` by the CLI adapter (conclusions other than
  named-class subsumption); **whelk-rs**: 86 of 271, same adapter limits, plus it cannot detect
  inconsistency except through `owl:Thing` subsumed by `owl:Nothing`. These two are baselines of what a
  thin command-line adapter can do, not verdicts on the reasoners: for those see the next bullet.
- **rustdl and whelk-rs through their library APIs** (`rustdl-lib`, `whelk-lib`; TASK-81, run
  2026-12-04 on the same commits; `README.md` describes the adapters): rustdl passes **206 of 271**
  (CLI 142), whelk-rs **127** (CLI 86). Rerun 2026-12-04 by TASK-278, which taught the whelk
  adapter to ask `C ⊑ ¬D` as `C ⊓ D ⊑ ⊥` (125 before); the failures are triaged by cause in
  [../docs/reports/lib-adapter-triage.md](../docs/reports/lib-adapter-triage.md). Every test the CLI runs passed still passes.
  - rustdl-lib: 59 wrong answers, 4 unsupported (anonymous individuals in the conclusion), 2
    timeouts (one of them, `Consistent-but-all-unsat`, sometimes hits the 3 GiB memory limit instead). Its inconsistency score is the CLI's (56 of 98); the
    gain is in entailment (3 to 57 of 79) and non-entailment (1 to 8 of 9).
  - whelk-lib: 120 wrong answers, 24 unsupported. It is an EL reasoner: 52 of 66 on the EL profile
    (CLI 26, ELK 49). It says "consistent" for 94 of the 98 inconsistency tests, and its 85 of 85
    consistency passes carry no weight for the same reason.
  - Neither gives a wrong "inconsistent" or "entailed" in the main scope. Outside it both fail the
    same four non-entailment tests as Pellet and HermiT.
  - Not strictly like for like: the library runs include the four premises recovered by
    `export_failed.py` (the CLI rows count them `PARSE_ERROR`; both adapters pass three of them),
    read `.ofn` for both reasoners (the whelk CLI reads RDF/XML), and give one 30 s budget per test
    rather than per CLI call. The adapter's choice of how to pose a question matters: asking
    rustdl for chains and class-expression instances through its own queries rather than only by
    refutation moved it from 199 to 206.

### Main scope (DIRECT, DL, Approved/Proposed), one result per test

| reasoner | tests | PASS | FAIL | UNSUPPORTED | PARSE_ERROR | TIMEOUT | MEMORY_LIMIT | ERROR | wall s |
|---|---|---|---|---|---|---|---|---|---|
| pellet | 271 | 262 | 5 | 2 | 2 | 0 | 0 | 0 | 224 |
| hermit | 271 | 267 | 0 | 0 | 2 | 2 | 0 | 0 | 580 |
| factpp | 271 | 237 | 10 | 0 | 2 | 0 | 1 | 21 | 545 |
| jfact | 271 | 245 | 13 | 0 | 2 | 1 | 0 | 10 | 651 |
| elk | 271 | 123 | 146 | 0 | 2 | 0 | 0 | 0 | 9 |
| rustdl | 271 | 142 | 41 | 82 | 4 | 0 | 0 | 2 | 219 |
| whelk | 271 | 86 | 99 | 82 | 4 | 0 | 0 | 0 | 0 |
| rustdl-lib | 271 | 206 | 59 | 4 | 0 | 2 | 0 | 0 | 300 |
| whelk-lib | 271 | 127 | 120 | 24 | 0 | 0 | 0 | 0 | 1 |

### By profile (main scope; a test counts in every profile it satisfies; pass / total)

| reasoner | EL | QL | RL | DL only |
|---|---|---|---|---|
| pellet | 65 / 66 | 44 / 45 | 69 / 71 | 175 / 182 |
| hermit | 66 / 66 | 45 / 45 | 71 / 71 | 178 / 182 |
| factpp | 58 / 66 | 43 / 45 | 60 / 71 | 162 / 182 |
| jfact | 57 / 66 | 43 / 45 | 63 / 71 | 169 / 182 |
| elk | 49 / 66 | 36 / 45 | 42 / 71 | 69 / 182 |
| rustdl | 33 / 66 | 27 / 45 | 38 / 71 | 99 / 182 |
| whelk | 26 / 66 | 22 / 45 | 26 / 71 | 57 / 182 |
| rustdl-lib | 57 / 66 | 41 / 45 | 60 / 71 | 133 / 182 |
| whelk-lib | 52 / 66 | 37 / 45 | 46 / 71 | 69 / 182 |

### By test kind (main scope; pass / total)

| reasoner | consistency | inconsistency | entailment | non-entailment |
|---|---|---|---|---|
| pellet | 82 / 85 | 97 / 98 | 74 / 79 | 9 / 9 |
| hermit | 83 / 85 | 98 / 98 | 78 / 79 | 8 / 9 |
| factpp | 78 / 85 | 88 / 98 | 67 / 79 | 4 / 9 |
| jfact | 80 / 85 | 91 / 98 | 67 / 79 | 7 / 9 |
| elk | 83 / 85 | 5 / 98 | 26 / 79 | 9 / 9 |
| rustdl | 82 / 85 | 56 / 98 | 3 / 79 | 1 / 9 |
| whelk | 82 / 85 | 1 / 98 | 2 / 79 | 1 / 9 |
| rustdl-lib | 85 / 85 | 56 / 98 | 57 / 79 | 8 / 9 |
| whelk-lib | 85 / 85 | 4 / 98 | 32 / 79 | 6 / 9 |

### Outside the main scope (extra credit, no status, not DL), all tests that were run

| reasoner | tests | PASS | FAIL | UNSUPPORTED | PARSE_ERROR | TIMEOUT | MEMORY_LIMIT | ERROR |
|---|---|---|---|---|---|---|---|---|
| pellet | 206 | 159 | 38 | 0 | 0 | 7 | 0 | 2 |
| hermit | 206 | 148 | 38 | 0 | 0 | 16 | 0 | 4 |
| factpp | 206 | 150 | 29 | 0 | 0 | 4 | 3 | 20 |
| jfact | 206 | 148 | 36 | 0 | 0 | 8 | 0 | 14 |
| elk | 206 | 138 | 67 | 0 | 0 | 0 | 0 | 1 |
| rustdl | 206 | 54 | 18 | 120 | 1 | 4 | 0 | 9 |
| whelk | 206 | 42 | 36 | 122 | 1 | 0 | 0 | 5 |
| rustdl-lib | 206 | 150 | 47 | 2 | 2 | 5 | 0 | 0 |
| whelk-lib | 206 | 123 | 68 | 11 | 4 | 0 | 0 | 0 |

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

**factpp** (34)

- `Datatype-DataComplementOf-001` (consistency, DL) FAIL 
- `Datatype-Float-Discrete-001` (inconsistency, DL) FAIL 
- `Inconsistent Byte Filler` (inconsistency, DL) FAIL 
- `Inconsistent Disjoint Dataproperties` (inconsistency, DL) FAIL 
- `Inconsistent String Pattern with Disjoint Dataproperties` (inconsistency, DL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported facet 'getPattern'
- `Minus Infinity is not in owl:real` (inconsistency, DL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2001/XMLSchema#unsigned
- `New-Feature-DisjointDataProperties-001` (inconsistency, DL,QL,RL) FAIL 
- `New-Feature-DisjointDataProperties-002` (entailment, DL,QL,RL) FAIL 
- `New-Feature-Keys-001` (entailment, DL,EL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-002` (inconsistency, DL,EL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-003` (entailment, DL,EL,RL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-004` (non-entailment, DL,EL,RL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-005` (consistency, DL,EL,RL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-006` (inconsistency, DL,EL,RL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Keys-007` (non-entailment, DL,EL) ERROR ReasonerInternalException: FaCT++ Kernel: unsupported operation 'getObjectPropertyKey'
- `New-Feature-Rational-001` (consistency, DL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2002/07/owl#rational'
- `New-Feature-Rational-002` (inconsistency, DL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2002/07/owl#rational'
- `New-Feature-Rational-003` (consistency, DL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2002/07/owl#rational'
- `Plus and Minus Zero are Distinct` (inconsistency, DL,EL,RL) FAIL 
- `Qualified-cardinality-boolean` (entailment, DL) FAIL 
- `Qualified-cardinality-restricted-int` (entailment, DL) FAIL 
- `WebOnt-AnnotationProperty-002` (entailment, DL) ERROR ReasonerInternalException: individual name expected in the isInstance()
- `WebOnt-I4.6-004` (non-entailment, DL,RL) ERROR ReasonerInternalException: Only known individuals are allowed in the isSameAs()
- `WebOnt-I5.8-007` (non-entailment, DL,RL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2001/XMLSchema#unsigned
- `WebOnt-I5.8-008` (entailment, DL,RL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2001/XMLSchema#unsigned
- `WebOnt-I5.8-009` (entailment, DL,RL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2001/XMLSchema#nonPosit
- `WebOnt-I5.8-010` (entailment, DL) ERROR ReasonerInternalException: Unsupported datatype 'http://www.w3.org/2001/XMLSchema#nonPosit
- `WebOnt-allValuesFrom-002` (non-entailment, DL) ERROR ReasonerInternalException: Unable to register '_:genid1289' as a individual
- `WebOnt-description-logic-661` (entailment, DL) MEMORY_LIMIT cgroup MemoryMax 3G hit (oom-kill, verified)
- `WebOnt-miscellaneous-001` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-002` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-202` (consistency, DL) FAIL 
- `WebOnt-someValuesFrom-003` (entailment, DL) ERROR ReasonerInternalException: Unable to register '_:genid1292' as a individual
- `somevaluesfrom2bnode` (entailment, DL) ERROR ReasonerInternalException: Unable to register '_:genid1290' as a individual

**jfact** (26)

- `Consistent owl:real range with DataOneOf` (consistency, DL) FAIL 
- `Consistent-but-all-unsat` (entailment, DL) FAIL 
- `Inconsistent Disjoint Dataproperties` (inconsistency, DL) FAIL 
- `Inconsistent String Pattern with Disjoint Dataproperties` (inconsistency, DL) FAIL 
- `New-Feature-DataQCR-001` (entailment, DL) FAIL 
- `New-Feature-DisjointDataProperties-001` (inconsistency, DL,QL,RL) FAIL 
- `New-Feature-DisjointDataProperties-002` (entailment, DL,QL,RL) FAIL 
- `New-Feature-Keys-001` (entailment, DL,EL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-002` (inconsistency, DL,EL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-003` (entailment, DL,EL,RL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-004` (non-entailment, DL,EL,RL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-005` (consistency, DL,EL,RL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-006` (inconsistency, DL,EL,RL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Keys-007` (non-entailment, DL,EL) ERROR ReasonerInternalException: JFact Kernel: unsupported operation 'getDataPropertyKey'
- `New-Feature-Rational-002` (inconsistency, DL) FAIL 
- `New-Feature-SelfRestriction-001` (entailment, DL,EL) ERROR ReasonerInternalException: Invalid role expression
- `New-Feature-SelfRestriction-002` (entailment, DL,EL) ERROR ReasonerInternalException: Invalid role expression
- `WebOnt-I5.8-008` (entailment, DL,RL) ERROR ClassCastException: class java.lang.Long cannot be cast to class java.lang.Integer (java.l
- `WebOnt-I5.8-009` (entailment, DL,RL) FAIL 
- `WebOnt-description-logic-661` (entailment, DL) TIMEOUT 
- `WebOnt-miscellaneous-001` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-002` (consistency, DL) PARSE_ERROR OWLOntologyRenameException: Could not rename ontology. An ontology with this ID already ex
- `WebOnt-miscellaneous-202` (consistency, DL) FAIL 
- `WebOnt-someValuesFrom-003` (entailment, DL) FAIL 
- `one=two` (inconsistency, DL) FAIL 
- `somevaluesfrom2bnode` (entailment, DL) FAIL 

**elk** (148)

148 non-passing tests, too many to list here (146 FAIL, 2 PARSE_ERROR); see `results/elk.tsv`.

**rustdl** (129)

129 non-passing tests, too many to list here (2 ERROR, 41 FAIL, 4 PARSE_ERROR, 82 UNSUPPORTED); see `results/rustdl.tsv`.

**whelk** (185)

185 non-passing tests, too many to list here (99 FAIL, 4 PARSE_ERROR, 82 UNSUPPORTED); see `results/whelk.tsv`.


**rustdl-lib** (65)

65 non-passing tests, too many to list here (59 FAIL, 2 TIMEOUT, 4 UNSUPPORTED); see `results/rustdl-lib.tsv`.

**whelk-lib** (146)

144 non-passing tests, too many to list here (120 FAIL, 24 UNSUPPORTED); see `results/whelk-lib.tsv`.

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
| `WebOnt-miscellaneous-202` | inconsistent | two `rdf:XMLLiteral` values that differ only in attribute order are equal after canonicalisation, so the functional property is satisfied; Pellet does not canonicalise | follow the test: pellet-rs supports `rdf:XMLLiteral` (canonical XML as the value; TASK-222), passes -202, -203 and -204 (a deviation, `docs/deviations.md`) |
| `Inconsistent String Pattern with Disjoint Dataproperties` | UnsupportedOperationException | `pattern` facet with disjoint data properties not supported | follow the test (TASK-223): pellet-rs answers `xsd:pattern` on the string types (regular languages, `src/datatypes/pattern.rs`), so it passes; a deviation (`docs/deviations.md`) |
| `New-Feature-ObjectPropertyChain-BJP-002` | UnsupportedOperationException | Pellet's OWL API `isEntailed` cannot answer `SubObjectPropertyOf` with a chain; the core may | follow the test; EL relevant (chains are in EL) so this one matters |
| `WebOnt-miscellaneous-001`, `-002` | PARSE_ERROR | OWL API `OWLOntologyRenameException`: the premise has the same ontology IRI as one of its imports (the Wine and Food ontologies import each other). Hits HermiT too; a limit of the OWL API closure loader, not a reasoner failure | recovered (TASK-222): `conformance/export_failed.py` and `export.sh` merge the premise and its import with the OWL API (`ToFunctional`), and pellet-rs finds both consistent. Also recovered there: -202 and -203 (the OWL API cannot store their `rdf:XMLLiteral` literals) |

Outside the main scope (extra credit, no status, tests not in DL) Pellet times out on seven tests and
fails 38 more; these are not gate cases (see `results/pellet.tsv`) and are not decided here.

## Notes for the plan

- Pellet and HermiT both pass 260 of the 271 main-scope tests, so those are safe stage 1 targets. The failing
  tests above are the pellet-rs known-failures starting list (`known_failures.tsv`).
- Wall-clock (feeds TASK-77): the whole suite is cheap. Pellet 224 s and HermiT 580 s are almost all
  30 s timeouts (7 and about 16 outside the main scope, plus 2 for HermiT inside it); a shorter limit
  would cut this proportionally. hermit-rs: 9.6 s run (plus a 29 s release build). ELK 9 s.
- FaCT++ and JFact (TASK-80) run with `run_factpp.sh`: one JVM per test, one at a time, heap 1 GB and a 3 GB
  cgroup cap (`systemd-run --user --scope -p MemoryMax=3G -p MemorySwapMax=0`), because FaCT++ is native code:
  `-Xmx` does not bound it and `Thread.stop` cannot reclaim a timed-out test. A JVM that dies quickly with no row
  is recorded as `MEMORY_LIMIT` (checked against the journal's `oom-kill` for the four FaCT++ cases). Wall-clock
  545 s (FaCT++) and 651 s (JFact), dominated by JVM start-up per test (about 1.1 s each) and 30 s timeouts; one JVM
  per test makes the figures not comparable with the single-JVM runs of the others.
- Differences between this harness and HermiT's: an inconsistent premise entails everything (as in
  HermiT's harness); the verdict for an entailment test is the entailment answer only (Pellet's
  `owlwg` runner also runs a consistency check of the premise).
- The `profiles` column uses the W3C metadata. 164 of the 485 tests satisfy no profile (OWL Full
  only); those with DIRECT semantics were run and are in the "outside" table.
