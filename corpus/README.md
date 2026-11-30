# EL test corpus

`manifest.json` lists every test input: `id`, `source`, `root` + `path`, `format`
and the expected result. `data/` (gitignored, about 330 MB) holds the derived files and is
rebuilt by `build_manifest.py`. Inputs, none of which are copied into the repo:

| source | what | where from |
|---|---|---|
| `whelk-rs inference-tests` | 5 fixture sets: `-asserted` ontology, `-entailed` (must be entailed), `-invalid` (must not be) | read in place, `whelk-rs/master/src/data/inference-tests` (override: `WHELK_RS_FIXTURES`) |
| `OWL 2 WG test cases` | 85 tests tagged profile EL: consistency, inconsistency, entailment, non-entailment, profile identification | extracted from `pellet-java/src/owlapi/src/test/resources/test_data/owlwg/semantics-direct.rdf` (WG export, in the Pellet clone from `docs/gold-standard.md`) into `data/owl2-wg/` |
| `ontology-corpus (BioPortal)` | 141 ontologies that horned-profile reports as EL-conformant and horned-owl reads completely | `~/src/rust/ontology-corpus` (`results/profile-full.jsonl`, `corpus/*.gz`), decompressed into `data/ontology-corpus/`. That corpus is fetched by horned-corpus `fetch` (BioPortal API key) |

Regenerate: `corpus/build_manifest.py` (env: `WHELK_RS`, `PELLET_JAVA`, `ONT_CORPUS`).

## Expected results

- whelk: `expected.kind = "subsumptions"` with `entailed` / `not_entailed` file paths.
- WG: `consistent`, `inconsistent`, `entails` (+`conclusion`), `not_entails` (+`non_conclusion`),
  `profile`. `status` is the WG status (Approved, Proposed, None); `alternative_semantics` and
  `needs_import` flag tests the runner may need to treat specially.
- corpus: `kind = "gold-standard", status = "pending"`: Pellet is the ground truth, so the expected
  result is its output from `gold-standard/run.sh` (`gold-standard/run_corpus.sh` for the whole corpus). `crosscheck`
  holds the ELK and HermiT outcomes from the earlier horned-corpus `reason` sweep, for sanity only.

Test `tests/corpus_manifest.rs` checks that everything loads with horned-owl 5.0.0
(`CORPUS_FULL=1` includes the large ontology-corpus entries). Some WG RDF/XML premises parse
incompletely (OWL 1 style, undeclared entities); the test notes them but does not fail.

## Conformance runner

`tests/conformance.rs` runs a `pellet::reasoner::Reasoner` over every manifest entry
(`cargo test --test conformance -- --nocapture` prints the per-case report). One test runs
the `NullReasoner` (harness check), the other `GoldStandardAdapter` (pellet-rs; non-EL cases are
skipped as unsupported). Gold standard results are read from `data/gold-standard/<id>.tsv` (so
`data/gold-standard/corpus/<name>.tsv`, made by `gold-standard/run.sh`); entries without one are skipped.
`known_failures.txt` lists ids expected to fail. Cases checked by named-class subsumption
only skip conclusions with other axiom types.

## Imports

Pellet's OWL API loader would fetch `owl:imports` from the network, which is neither reproducible nor
what horned-owl does. Instead the import closure of every corpus ontology is downloaded once, and both
sides read only that copy.

- `fetch_imports.py` walks the closure (imports are listed by `gold-standard/ListImports.java`, so entities,
  `xml:base` and every syntax are handled), fetching one document at a time with a pause and a generic
  User-Agent. Re-running fetches only what is missing; delete a row of the lock to refetch it.
- `imports.lock.tsv` (committed) records each import IRI: status (`ok`, `unavailable`, `unparseable`),
  final URL, sha256, size, file, first referrer, note. The documents themselves are not committed
  (`data/` is gitignored, like the rest of the derived data; the lock is what makes it reproducible, and
  `fetch_imports.py` rebuilds it, though a server may by then have changed or dropped a file; check the sha256).
- `data/imports/catalog.xml` (generated) is an OASIS XML catalog, import IRI to file, for the `ok` rows.
- The gold standard (`gold-standard/LocalImports.java`, used by `PelletTsv` and `PelletProfile`) reads that catalog
  and the containers run with `--network none`. An import that is not in the catalog makes the load fail,
  so an ontology with a dead import has no gold standard result (it is in `failures.tsv`) rather than a result
  computed from a different closure.
- pellet-rs: `pellet::imports::load_with_imports` (`src/imports.rs`) loads a document and its closure through
  horned-owl 5.0.0's public API (`closure_reader::read_to_closure` with `ParserConfiguration::catalog` and
  `local_only`, the catalog from the `horned-catalog` dependency) and merges the closure into one ontology.
  The CLI (`--catalog`), `tests/common::load_with_imports` and so the conformance and BioPortal runners use it
  for the documents that declare imports (`first_seen_in` in `imports.lock.tsv`).

## Benchmark set (TASK-149)

`bench/manifest.json` lists four large ontologies outside the conformance manifest: GO, GALEN, EFO and NCIT
(`bench/prepare_data.sh` builds `data/bench-corpus/`). Pellet gives no result for any of them in 30 to 60 minutes
(`failures.tsv`, with the last phase reached), so they have timings but no gold standard TSV. Run
`MANIFEST=bench/manifest.json gold-standard/run_corpus.sh bench/` and `bench/run_bench.py --set bench`; see
architecture.md section 20.

## Gold standard gaps (TASK-84)

132 of the 141 corpus ontologies had an gold standard TSV after TASK-73; FTC and FYPO were then retried with a
larger limit, so 134 now do. The 7 without one stay skipped by the conformance runner, with the reason in
`data/gold-standard/failures.tsv` (gitignored) and, for the dead imports, in `IMPORT_GAPS` in `tests/common/runner.rs`.

- FTC and FYPO: Pellet needs 494 s and 534 s (`TIMEOUT=1800 MEM=8g XMX=6g gold-standard/run_corpus.sh corpus/FTC`,
  one at a time, `FORCE_RETRY=1`), so they time out at the default 300 s / 4 GB and are no longer gaps.
- TCO: known Pellet timeout, no TSV. PelletTsv did not finish in 1800 s with `--memory=8g -Xmx6g`
  (stopped there as hopeless). `PelletProfile` fails differently: Pellet's own EL classifier throws
  `ConcurrentModificationException` in `SimplifiedELClassifier.addSuccessor` (recursive, `HashMap`
  iterator), a Pellet bug on this ontology, not a loading problem.
- FDSAJFAHSJK, ISO-ANNOTATIONS, NEUMORE, OCDM, PVONTO: imports that are dead (404, reset, 403) and so
  not in the local closure (`imports.lock.tsv`). Phil decided they stay skipped: no `MISSING_IMPORTS=silent`
  mode, since a result computed from a partial closure would not be a trustworthy comparison.
- HPIO: the "malformed XML, unterminated `hr` element" error was not in `HPIO.owl` (it is well formed). It
  came from the dead import `http://purl.org/obo/owl/relationship`, whose URL returned an HTML page when
  the gold standard still fetched over the network. With the local closure it is a dead import like the others
  (`relationship` is `unavailable` in `imports.lock.tsv`).

## Stage 2: BioPortal against the gold standard (TASK-76)

`tests/bioportal.rs`, opt-in because it is long:

    BIOPORTAL_FULL=1 BIOPORTAL_TIMEOUT_SECS=120 systemd-run --user --scope -p MemoryMax=6G \
        cargo test --release --test bioportal -- --nocapture

Each of the 141 `corpus/` ontologies runs in its own child process (the test binary re-run with
`BIOPORTAL_CHILD=<id>`), so an over-limit case is killed rather than abandoned, peak memory is measured
(`VmHWM`), and a crash in one ontology does not end the run. Outcomes: `agree` (consistency and the whole
classification equal the gold standard's), `disagree`, `known` (listed in `known_failures.txt`), `timeout`,
`declined` (the EL gate refuses it), `skipped` (size cap, no gold standard TSV, dead imports) and `failed` (load
error, panic, killed). Timeouts, declines and skips never fail the test; unlisted `disagree`/`failed` and a
listed case that now agrees do. Consistency is compared first and counted on its own.

Settings (environment): `BIOPORTAL_TIMEOUT_SECS` (default 60; `SLOW_CASES` in `tests/common/runner.rs`
overrides it for FTC), `BIOPORTAL_MAX_MB` (size cap on the source file; default none), `BIOPORTAL_ONLY=id,id`,
`BIOPORTAL_REPORT_DIR` (default `target/bioportal`). It writes `bioportal.tsv` (one row per ontology:
outcome, bytes, wall/load/classify seconds, peak MB, subsumptions, unsat, consistency, note) and
`bioportal-summary.txt` (counts, slowest ten, lists of timeouts, disagreements and failures).

First full run (release, 2026-11-22, 120 s limit): 141 ontologies in 282 s: 89 agree, 3 known (EPIE, EPIP,
NPDX, TASK-86), 0 disagree, 0 timeout, 41 declined (not EL, individuals, data properties), 8 skipped (7 gold standard
gaps, plus one `skip` entry), 0 failed; consistency checked on 92, no disagreement. FTC is 266 s of the 282 s
(257 s classifying, 8 s parsing, 670 MB peak); the next slowest is TTO at 2.7 s, so the stage 2 budget is
dominated by one ontology. Declined ontologies cost under 2 s each (parsing).

Where FTC's time goes: not loading, taxonomy or TSV (parse 8 s, kb load under 1 s, hierarchy 0.2 s, TSV print
and parse 0.6 s); 187 to 201 s is `el::saturation::saturate`. FTC has complex roles (transitive or chains), so
edges are composed; the saturation ends with 175,239 concepts, 5.0 million super-class pairs (largest 1,394)
and 4.6 million predecessor edges (one concept has 189,933 predecessors). Likely cost: `add_super_class` copies
the super classes of `sup` and every predecessor list of `sub` for each new pair, and `composed_edges` builds a
vector over all predecessors for each new edge. No sampling profiler was available (perf is blocked by
`perf_event_paranoid=4`, gdb could not attach), so this is from phase timing and the size counts, not a profile.

## Inconsistent gold standard entries (TASK-92)

Of the 134 gold standard TSVs exactly two say `consistent false`: `CSTD` and `MRO`. Both verdicts are right; the
gold standard harness is not at fault, and no TSV was regenerated. Method: `gold-standard/explain.sh FILE` (Pellet's own
explanation, falling back to delta debugging over the axioms when Pellet cannot explain), plus ROBOT with
HermiT and ELK and the hermit-rs / whelk-rs binaries on minimal repros.

- `CSTD` is genuinely inconsistent (a real ABox clash, no imports, no datatypes). `liver_disease` is asserted
  to be a `medical_condition` and a `Taste_disorders`; `medical_condition` is a subclass of
  `past_history_and_chronic_diseases`, which is a subclass of `Chemosensory_phenotyping`, and
  `DisjointClasses(Chemosensory_phenotyping, Smell_disorders, Subjects, Taste_disorders)`. Five axioms.
  Java HermiT (ROBOT), ELK (ROBOT) and hermit-rs agree it is inconsistent. whelk-rs reports it consistent:
  it does not check ABox clashes (even a five-axiom repro with one individual in two disjoint classes
  classifies without complaint), so that is a whelk-rs limitation, not a corpus or gold standard problem.
- `MRO` is inconsistent only because of an ill-typed literal: `started_on "26 april 2015"^^xsd:dateTime` (and
  `"26 dec 2014"`) on two individuals; the single axiom `DataPropertyAssertion(started_on Operation_Maitri
  "26 april 2015"^^xsd:dateTime)` is already an inconsistent set for Pellet. By OWL 2 an ill-typed literal
  denotes nothing, so the ontology has no model (strictly it is not a valid OWL 2 DL ontology). Java HermiT
  and hermit-rs refuse to load it (malformed literal); ELK ignores datatype assertions outside EL and says
  consistent; whelk-rs ignores the literal. pellet-rs should follow Pellet here once it handles data
  properties (until then it declines both).
- Reasoner caveat in `conformance/diff_reasoners.py`: hermit-rs exits 0 after printing
  `It all went pear-shaped: InconsistentOntologyException` on stderr, which the adapter used to read as
  "consistent" with an empty hierarchy (the original TASK-5 observation); it now reports inconsistent
  (CSTD agrees with the gold standard) or ERROR (MRO, malformed literal).

## Feature worktrees (TASK-236, TASK-246)

`corpus/data`, `conformance/data` and the whelk-rs fixtures are gitignored, so a worktree such as
`pellet-rs/feature/<name>` has none. The tests (`tests/common/mod.rs`) and the scripts
(`gold-standard/lib.sh`) look in the checkout, then in the nearest ancestor's `main/` worktree, so no
symlink is needed; `PELLET_CORPUS_DATA` and `WHELK_RS_FIXTURES` override. Checked in TASK-246: a fresh
worktree with no symlink passes `corpus_manifest`, `imports`, `conformance` and `w3c`. A worktree that
still needed one was most likely made from a `main` older than TASK-236 (f06a97f), or sits outside a
directory that has a `main/` sibling (then set `PELLET_CORPUS_DATA`). A relative symlink in an old
worktree can dangle, so use an absolute target or none.
