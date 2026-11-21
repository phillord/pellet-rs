# W3C OWL 2 conformance baseline (TASK-78)

Runs the W3C OWL 2 test cases (consistency, inconsistency, entailment, non-entailment) against
existing reasoners, using the expected result each test carries. Results and analysis:
[RESULTS.md](RESULTS.md); raw per-test results in `results/`.

## Test source

`data/w3c/all.rdf`: the owl.semanticweb.org test case export (query `[[Category:Test Case]]`, every
status except Rejected, all semantics and species; 492 test cases, sha256 `a703d36b...`). The wiki
`exports/` URL is gone, so `fetch.sh` copies it from `hermit-rs/tests/owl_wg/all.rdf` (override with
`W3C_ALL_RDF`). Pellet's `semantics-direct.rdf` (488 cases) and the OWL API copy (338, Approved
only) are subsets. Parsing and expected results come from Pellet's own `owlwg` harness (test-jar
of the build in `docs/oracle.md`), so no reasoner output is ever used as an expectation.

## Scripts

| script | what |
|---|---|
| `fetch.sh` | data/w3c/all.rdf, HermiT 1.4.3.456 + OWL API 4.5.6 (Maven Central), ELK 0.6.0 (GitHub release) into `data/` (gitignored) |
| `run_java.sh pellet\|hermit\|elk [TIMEOUT_MS] [ID_SUBSTR]` | `java/WgRun.java` through OWL API 4 reasoner factories, in `maven:3.6-jdk-8`; one thread per test, `Thread.stop` on timeout (default 30 s); hard cap 20 min per run |
| `run_factpp.sh factpp\|jfact [TIMEOUT_MS] [ID_SUBSTR]` | FaCT++ / JFact through their OWL API 4.3.1 binding on host JDK 11 (needs `oracle/factpp/build.sh`): same `WgRun`, one JVM per test, run serially, 3 GB cgroup cap; a quick JVM death is `MEMORY_LIMIT` |
| `export.sh` | `java/WgExport.java`: DIRECT-semantics premises/conclusions as `.ofn` + `.owl` in `data/export/`, `manifest.tsv` |
| `run_cli.py rustdl\|whelk [TIMEOUT_S] [ID_SUBSTR]` | drives the `rustdl` and `whelk` binaries (build with `cargo build --release`, in `rustdl/` with `-p owl-dl-cli`, and `whelk-rs/master/`) over the export; one process per test with a timeout (default 30 s) |
| hermit-rs | `cargo test --release --test owl_wg_conformance -- --nocapture` in `hermit-rs/` (its own harness; per-test timeout 15 s in child processes; writes the gitignored `tests/owl_wg/results.txt`, copied to `results/hermit-rs.txt`) |
| `report.py [results]` | the tables in RESULTS.md |

Result columns: `id kind status semantics profiles reasoner result ms detail`. Results: `PASS`, `FAIL`
(wrong answer), `UNSUPPORTED` (reasoner or adapter cannot answer), `PARSE_ERROR` (input could not
be loaded), `TIMEOUT`, `MEMORY_LIMIT`, `ERROR`, `OUT_OF_SCOPE` (no DIRECT semantics; not run).
`profiles` is the set of syntactic profiles the test ontologies satisfy per the test metadata.

## Re-running everything

```
conformance/fetch.sh && conformance/export.sh
for r in pellet hermit elk; do conformance/run_java.sh $r; done
for r in rustdl whelk; do conformance/run_cli.py $r; done
for r in factpp jfact; do conformance/run_factpp.sh $r; done
cp data/results/*.tsv data/results/*.wall results/ && conformance/report.py results
```

About 25 minutes wall-clock in total, dominated by timeouts (HermiT 10 min, Pellet 4, rustdl 4).

## Stage 1 gate for pellet-rs (TASK-75)

`cargo test --test w3c -- --nocapture` (`tests/w3c.rs`, shared runner in `tests/common/runner.rs`)
runs a pellet-rs `Reasoner` over `data/export/manifest.tsv` (made by `fetch.sh` and `export.sh`;
the test is skipped with a message if that is missing). Expected results are the test kinds from
the W3C metadata. In scope: Approved and Proposed tests in the OWL 2 DL profile (EL-tagged ones
run first, as a separate group); skipped and counted separately: other statuses, non-DL tests,
failed exports, and entailments whose conclusion is not named-class subsumptions (the only
thing the `Reasoner` interface can answer today). Each case has `W3C_TIMEOUT_SECS` (default 10)
on its own thread; a case that overruns is a failure and its thread is left running.
Regressions fail the test: a failure not in `pellet_rs_known_failures.txt`, or a listed case
that now passes. `W3C_BLESS=1` rewrites that file from the current results. It currently holds
every failure of the stub `NullReasoner`.
