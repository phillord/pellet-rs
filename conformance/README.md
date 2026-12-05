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
of the build in `docs/gold-standard.md`), so no reasoner output is ever used as an expectation.

## Scripts

| script | what |
|---|---|
| `fetch.sh` | data/w3c/all.rdf, HermiT 1.4.3.456 + OWL API 4.5.6 (Maven Central), ELK 0.6.0 (GitHub release) into `data/` (gitignored) |
| `run_java.sh pellet\|hermit\|elk [TIMEOUT_MS] [ID_SUBSTR]` | `java/WgRun.java` through OWL API 4 reasoner factories, in `maven:3.6-jdk-8`; one thread per test, `Thread.stop` on timeout (default 30 s); hard cap 20 min per run |
| `run_factpp.sh factpp\|jfact [TIMEOUT_MS] [ID_SUBSTR]` | FaCT++ / JFact through their OWL API 4.3.1 binding on host JDK 11 (needs `gold-standard/factpp/build.sh`): same `WgRun`, one JVM per test, run serially, 3 GB cgroup cap; a quick JVM death is `MEMORY_LIMIT` |
| `export.sh` | `java/WgExport.java`: DIRECT-semantics premises/conclusions as `.ofn` + `.owl` in `data/export/`, `manifest.tsv`; then `export_failed.py` and `gold-standard/ToFunctional.java` recover the premises the OWL API cannot export (WebOnt-miscellaneous-001, -002, -202, -203; their manifest rows say `recovered:ofn`; one more, `FS2RDF-equivalent-classes-3-annotation-ar`, has no status and stays failed) |
| `run_cli.py rustdl\|whelk [TIMEOUT_S] [ID_SUBSTR]` | drives the `rustdl` and `whelk` binaries (build with `cargo build --release`, in `rustdl/` with `-p owl-dl-cli`, and `whelk-rs/master/`) over the export; one process per test with a timeout (default 30 s) |
| `lib-adapters/build.sh`, then `run_cli.py rustdl-lib\|whelk-lib` | the same two reasoners through their library APIs (below) |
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
conformance/lib-adapters/build.sh
for r in rustdl whelk rustdl-lib whelk-lib; do conformance/run_cli.py $r; done
for r in factpp jfact; do conformance/run_factpp.sh $r; done
cp data/results/*.tsv data/results/*.wall results/ && conformance/report.py results
```

About 25 minutes wall-clock in total, dominated by timeouts (HermiT 10 min, Pellet 4, rustdl 4).

## Library-API adapters for rustdl and whelk-rs (TASK-81)

`lib-adapters/` holds two small binaries that link the local clones `rustdl/` and `whelk-rs/master/`
and answer one test each (consistency of the premise, or whether it entails every axiom of the
conclusion), so that these reasoners are not limited to what their command lines can ask.
`run_cli.py` runs each test in its own process, capped at 30 s and a 3 GiB data segment
(`MEMORY_LIMIT`); cap the whole run too (`systemd-run`, 4 GB).

- `common/`: loading (`premise.ofn`, `conclusion.ofn`), lowering of conclusion axioms to goals,
  the verdict. `rustdl/`, `whelk/`: how each reasoner answers a goal.
- rustdl: its own entry points where it has one (`is_consistent`, `is_subclass_of`,
  `class_expression_entailed_subclass`, `is_instance_of`, `class_expression_instances`,
  `justify::entails`), otherwise the usual refutation by `is_consistent`. The premise axioms it
  reports as dropped (`dropped_axioms`) go into the `detail` column of the results.
- whelk-rs: everything is a subsumption between probe classes, individuals as nominals;
  inconsistency is an unsatisfiable individual or `owl:Thing`. Data, negative and property
  disjointness goals, and expressions its `convert_expression` rejects, are `UNSUPPORTED`. A
  subsumption below a complement, `C ⊑ ¬D`, is also asked as `C ⊓ D ⊑ ⊥`. whelk
  drops premise axioms it cannot translate without saying so, so its consistency and
  non-entailment passes are not evidence of completeness.
- The failures are triaged by cause in
  [../docs/reports/lib-adapter-triage.md](../docs/reports/lib-adapter-triage.md).
- Both: anonymous individuals, `HasKey`, `DatatypeDefinition` and rules in a conclusion are
  `UNSUPPORTED`.
- pellet-rs does not depend on any of this. Each adapter is its own cargo workspace with its own
  lock file (seeded from the reasoner's); the rustdl one repeats rustdl's `[patch]` of horned-owl.
  `build.sh` makes the gitignored symlink `lib-adapters/reasoners` through which the manifests
  reach the clones, which are only read. Delete `lib-adapters/*/target` afterwards.
- Licences (checked 2026-12-04 for linking into these AGPL-3.0 binaries): rustdl MIT OR
  Apache-2.0, whelk-rs MIT (its `LICENSE`; no `license` field in the manifest); dependencies are
  permissive, LGPL-3.0 (horned-owl, pretty_rdf) or MPL-2.0+ (im, bitmaps, sized-chunks), all
  compatible. No code was copied from either.

## Stage 1 gate for pellet-rs (TASK-75)

`cargo test --test w3c -- --nocapture` (`tests/w3c.rs`, shared runner in `tests/common/runner.rs`)
runs a pellet-rs `Reasoner` over `data/export/manifest.tsv` (made by `fetch.sh` and `export.sh`;
the test is skipped with a message if that is missing). Expected results are the test kinds from
the W3C metadata. In scope: Approved and Proposed tests in the OWL 2 DL profile (EL-tagged ones
run first, as a separate group); skipped and counted separately: other statuses, non-DL tests,
failed exports, and entailments whose conclusion is not named-class subsumptions (the only
thing the `Reasoner` interface can answer today). Where the EL classifier declines an ontology, the adapter answers consistency and class
subsumption/unsatisfiability checks with the DL tableau (TASK-131; SHIQ with functional roles).
With only class assertions (no role assertions, `SameIndividual` or nominals) the individuals are
unrelated and consistency is the TBox plus one satisfiability check per individual; with role assertions, `SameIndividual` or
nominals (TASK-19) the tableau starts from all the individuals (nominal and guess rules, `docs/architecture.md` section 21); data properties
whose only range is `rdfs:Literal` (unqualified data cardinalities, `FunctionalDataProperty`) are
roles over free literal nodes (TASK-132; 28 to 113 pass in the other-DL group, no failures).
Conclusions that are class assertions on a named individual are decided too (TASK-130: the premise plus the negated
assertion is inconsistent).
TASK-109: annotation axioms in a conclusion have no Direct Semantics, so they are entailed by every
ontology and add no checks; a conclusion with no logical axioms is entailed (and as a non-conclusion it fails);
object property domain and range conclusions are subsumptions, and role axiom conclusions on non-EL premises go to the tableau
by the fresh-node reduction. TASK-134: so are reflexive, irreflexive, functional, inverse-functional, symmetric, asymmetric,
inverse and disjoint-property conclusions (no W3C case in scope has one; whelk's `go-extract` does). EL group 47, other-DL group 122 pass.
It still declines datatype ranges, negative property assertions, `HasKey`, and any axiom the loader skipped,
and conclusions made of `SameIndividual`, `DifferentIndividuals`, property or data assertions (TASK-132, TASK-22).
Each case has `W3C_TIMEOUT_SECS` (default 10)
on its own thread; a case that overruns is a failure and its thread is left running.
Regressions fail the test: a failure not in `pellet_rs_known_failures.txt`, or a listed case
that now passes. `W3C_BLESS=1` rewrites that file from the current results. It currently lists
nothing. (`wg/WebOnt-Nothing-001`, the horned-owl RDF reader bug, horned-owl TASK-52, is a known
failure of the corpus runner only: `corpus/known_failures.txt`.)

## Differential comparison with Pellet and other reasoners (TASK-5)

`diff_reasoners.py` classifies an ontology with several reasoners, normalises every result to the
gold standard TSV conventions (`gold-standard/PelletTsv.java`: `consistent`, `unsat`, `sub`, `type`) and reports
the lines that differ from the Pellet gold standard TSV. Pellet is the ground truth, pellet-rs the system
under test, the rest are cross-checks. A reasoner is judged only on the sections it provides: pellet-rs and
ELK (`gold-standard/ElkTsv.java`) give `type` lines, whelk, `hermit -c` and rustdl classes only. Where Pellet gives no
gold standard (GO, EFO, GALEN, NCIT), `--reference NAME` compares the others with reasoner NAME instead
(the night job uses `--reference elk`, docs/nightly.md).

```
conformance/diff_reasoners.py -r pellet-rs,whelk gold-standard/samples/small.ofn            # one file, gold-standard/samples/small.tsv
conformance/diff_reasoners.py -r pellet-rs,whelk,elk,hermit-rs --corpus AD-CDO        # manifest ids containing AD-CDO
conformance/diff_reasoners.py --corpus --out /tmp/diff                                # every manifest entry with an gold standard TSV: corpus, W3C wg cases, whelk fixtures
```

`--help` lists the options. Gold standard TSVs come from `corpus/data/gold-standard/` (`gold-standard/run_corpus.sh`)
or beside the file; the script never runs Pellet itself (it needs docker and a JVM). Per reasoner
and ontology the outcome is `OK`, `DIFF`, `DECLINED` (outside what it supports, e.g. pellet-rs on
non-EL), `UNAVAILABLE`, `ERROR` or `TIMEOUT`; exit status 1 when a
reasoner named by `--fail-on` (default pellet-rs) has a `DIFF`. Binaries: `$PELLET_RS` (default
`target/release/pellet-rs`, build with `cargo build --release`), `$WHELK`, `$ROBOT`, `$HERMIT`, `$RUSTDL`.

| reasoner | how | notes |
|---|---|---|
| pellet-rs | `pellet-rs classify --format tsv [--catalog C]` (`--catalog` for ontologies with imports) | exit 2 is `DECLINED`: not EL, or a refused incomplete RDF parse (horned-owl left triples unmapped); other non-zero exits are `ERROR`. A declined case is never counted as agreement, nor fails `--fail-on` |
| whelk | `whelk -i F --subsumptions --include-tautologies --include-owl-thing` | reads RDF/XML or OWL/XML only; other syntaxes are converted with ROBOT; its output has XML entities in IRIs, undone before comparing |
| elk | `gold-standard/ElkTsv.java` (ELK through the OWL API, on the jar next to `robot`; compiled with `javac` on first use; `$ROBOT_JAR`), same TSV as the Pellet gold standard, with `type` lines | works on incoherent ontologies (unsatisfiable classes reported), which `robot reason` refuses; imports via a ROBOT merge |
| hermit-rs | `hermit -c` (direct hierarchy, functional syntax), closed transitively | classes mentioned nowhere in its output are not judged |
| rustdl | `rustdl classify --json --pair-timeout-ms 0` (direct hierarchy, closed transitively) | reads OFN; other syntaxes are converted with ROBOT. Dropped axioms are `DECLINED`; a partial or `consistency_undetermined` result, a non-zero exit or a kill is `ERROR`. Killed if its resident and swapped memory exceeds `$RUSTDL_MAX_GB` GB (default 6). A class its output does not mention is not expected to have a `sub` line to owl:Thing |

Gold standard TSVs for the W3C wg cases and whelk fixtures come from `gold-standard/run_fixtures.sh` (one docker container,
`--memory=6g`, one java at a time); `whelk/go-extract` has none (Pellet runs out of memory). The full run and its
triage are in `docs/reports/differential-triage.md`.
