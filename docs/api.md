# pellet-rs public API

Decision: Phil, 2026-12-06 (TASK-321, from the TASK-304 readiness report).

## Stable

Stable within a 0.x minor version. Changing or removing any of these is a breaking change.

- Crate root functions: `classify`, `classify_with`, `classify_properties`,
  `classify_properties_with`, `expressivity`, `axiom_report`, `explain`, `explain_all`.
- Crate root types: `ClassHierarchy`, `PropertyHierarchy`, `PropertyTaxonomy`, `PelletReasoner`,
  `Refresh`, `AxiomReport`, `Entailment`, `Explanations`, `Justification`, `AxiomGenerator`,
  `AxiomSelection`, `Options`, `Interrupt`, `Interruption`, `Progress`, `ProgressMonitor`,
  `OperandOrder`.
- `Unsupported` (at the root, and as `pellet::reasoner::Unsupported`).
- The module `imports` (`load_with_imports`, `load_with_imports_lenient`).
- The module `syntax` (`Syntax`, `Read`, `read_file`, `read_file_lenient`, `is_incomplete_parse`).

The public structs and enums are not yet `non_exhaustive`; adding a variant or field before 1.0
is allowed within a minor version.

## Unstable

Everything else. Modules are either `pub(crate)` (`api`, `explanation`, `expressivity`, `fsm`,
`inferred`, `properties`, `rules`, `tbox`) or `pub` but `#[doc(hidden)]`, with a module doc line
saying so, because this crate's own binary, tests and examples use them (`kb`, `tableau`, `terms`,
`reasoner`, `options`, `taxonomy`, `datatypes`, `el`, `prof`, `alloc_profile`). The `pub`
ones may change or go in any release.

## Check

`tests/stable_api.rs` and the doc test in `src/lib.rs` use only the stable items (load, classify,
query, explain, update). Do not add unstable imports to them.
