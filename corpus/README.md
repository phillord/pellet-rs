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
