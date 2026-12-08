# pellet-rs exit codes

The `pellet-rs` command line exits with one of these codes. They are named in
`src/bin/pellet-rs.rs` (`mod exit`) and tested in `tests/cli.rs`. Scripts that
branch on them: `gold-standard/classify_crosscheck.sh`, `conformance/diff_reasoners.py`.
Add a code here first, then in the code; never reuse a number.

| Code | Name | Meaning |
|------|------|---------|
| 0 | success | Answered. A reader that closes standard output early (`\| head`) also ends with 0. |
| 1 | failed | File, parse or output error, or a query naming something the ontology lacks (an unknown individual or property). |
| 2 | usage | Bad command line (unknown option, bad `--timeout`, `--max 0`, no target for `explain`). clap exits with this itself, so it cannot be changed without wrapping clap. |
| 3 | inconsistent | `classify`, `realize`, `individuals` (except `--tsv`) or `explain` (except `--inconsistent`) on an inconsistent ontology, as Pellet's `InconsistentOntologyException`. |
| 4 | stopped | Stopped by `--timeout` or the first Ctrl-C. |
| 5 | not entailed | `explain` of something the ontology does not entail. |
| 6 | declined | Neither classifier handles the ontology (an unsupported axiom kind, or an RDF parse that dropped triples). No answer is given; the message lists what was unsupported. |
| 130 | killed | A second Ctrl-C ends the process at once. |

Before TASK-314 (2026-12-06) 2 meant both a usage error and a declined ontology; declined is now 6.
Library users do not see exit codes: 3, 4 and 6 are the variants `Inconsistent`, `Interrupted` and
`Unsupported` of `pellet::Error`.
