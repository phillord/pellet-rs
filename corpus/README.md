# EL test corpus

`manifest.json` lists every test input: `id`, `source`, `root` + `path`, `format`
and the expected result. `data/` (gitignored, about 330 MB) holds the derived files and is
rebuilt by `build_manifest.py`. Inputs, none of which are copied into the repo:

| source | what | where from |
|---|---|---|
| `whelk-rs inference-tests` | 5 fixture sets: `-asserted` ontology, `-entailed` (must be entailed), `-invalid` (must not be) | read in place, `whelk-rs/master/src/data/inference-tests` (override: `WHELK_RS_FIXTURES`) |
| `OWL 2 WG test cases` | 85 tests tagged profile EL: consistency, inconsistency, entailment, non-entailment, profile identification | extracted from `pellet-java/src/owlapi/src/test/resources/test_data/owlwg/semantics-direct.rdf` (WG export, in the Pellet clone from `docs/oracle.md`) into `data/owl2-wg/` |
| `ontology-corpus (BioPortal)` | 141 ontologies that horned-profile reports as EL-conformant and horned-owl reads completely | `~/src/rust/ontology-corpus` (`results/profile-full.jsonl`, `corpus/*.gz`), decompressed into `data/ontology-corpus/`. That corpus is fetched by horned-corpus `fetch` (BioPortal API key) |

Regenerate: `corpus/build_manifest.py` (env: `WHELK_RS`, `PELLET_JAVA`, `ONT_CORPUS`).

## Expected results

- whelk: `expected.kind = "subsumptions"` with `entailed` / `not_entailed` file paths.
- WG: `consistent`, `inconsistent`, `entails` (+`conclusion`), `not_entails` (+`non_conclusion`),
  `profile`. `status` is the WG status (Approved, Proposed, None); `alternative_semantics` and
  `needs_import` flag tests the runner may need to treat specially.
- corpus: `kind = "oracle", status = "pending"`: Pellet is the ground truth, so the expected
  result is its output from `oracle/run.sh`, to be filled in by the runner task. `crosscheck`
  holds the ELK and HermiT outcomes from the earlier horned-corpus `reason` sweep, for sanity only.

Test `tests/corpus_manifest.rs` checks that everything loads with horned-owl 5.0.0
(`CORPUS_FULL=1` includes the large ontology-corpus entries). Some WG RDF/XML premises parse
incompletely (OWL 1 style, undeclared entities); the test notes them but does not fail.

## Conformance runner

`tests/conformance.rs` runs a `pellet::reasoner::Reasoner` over every manifest entry
(`cargo test --test conformance -- --nocapture` prints the per-case report). Today it
runs the `NullReasoner`. Oracle results are read from `data/oracle/<id>.tsv` (so
`data/oracle/corpus/<name>.tsv`, made by `oracle/run.sh`); entries without one are skipped.
`known_failures.txt` lists ids expected to fail. Cases checked by named-class subsumption
only skip conclusions with other axiom types.

## Imports

Pellet's OWL API loader would fetch `owl:imports` from the network, which is neither reproducible nor
what horned-owl does. Instead the import closure of every corpus ontology is downloaded once, and both
sides read only that copy.

- `fetch_imports.py` walks the closure (imports are listed by `oracle/ListImports.java`, so entities,
  `xml:base` and every syntax are handled), fetching one document at a time with a pause and a generic
  User-Agent. Re-running fetches only what is missing; delete a row of the lock to refetch it.
- `imports.lock.tsv` (committed) records each import IRI: status (`ok`, `unavailable`, `unparseable`),
  final URL, sha256, size, file, first referrer, note. The documents themselves are not committed
  (`data/` is gitignored, like the rest of the derived data; the lock is what makes it reproducible, and
  `fetch_imports.py` rebuilds it, though a server may by then have changed or dropped a file; check the sha256).
- `data/imports/catalog.xml` (generated) is an OASIS XML catalog, import IRI to file, for the `ok` rows.
- The oracle (`oracle/LocalImports.java`, used by `PelletTsv` and `PelletProfile`) reads that catalog
  and the containers run with `--network none`. An import that is not in the catalog makes the load fail,
  so an ontology with a dead import has no oracle result (it is in `failures.tsv`) rather than a result
  computed from a different closure.
- pellet-rs: `tests/common::load_with_imports` loads a document and its closure through horned-owl 5.0.0's
  public API (`closure_reader::read_to_closure` with `ParserConfiguration::catalog` and `local_only`, the
  catalog from the `horned-catalog` dev-dependency) and merges the closure into one ontology. It is not yet
  used by the conformance runner (see TASK-88 notes).

## Oracle gaps (TASK-84)

132 of the 141 corpus ontologies had an oracle TSV after TASK-73; FTC and FYPO were then retried with a
larger limit, so 134 now do. The 7 without one stay skipped by the conformance runner, with the reason in
`data/oracle/failures.tsv` (gitignored) and, for the dead imports, in `IMPORT_GAPS` in `tests/common/runner.rs`.

- FTC and FYPO: Pellet needs 494 s and 534 s (`TIMEOUT=1800 MEM=8g XMX=6g oracle/run_corpus.sh corpus/FTC`,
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
  the oracle still fetched over the network. With the local closure it is a dead import like the others
  (`relationship` is `unavailable` in `imports.lock.tsv`).
