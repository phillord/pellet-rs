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
- Crate root constant: `VERSION: &str`, the version of the pellet-rs package.
- `Error`, the error of every call that can fail (`#[non_exhaustive]`).
- The module `imports` (`load_with_imports`, `load_with_imports_lenient`).
- The module `syntax` (`Syntax`, `Read`, `read_file`, `read_file_lenient`, `is_incomplete_parse`).

Apart from `Error` the public structs and enums are not yet `non_exhaustive`; adding a variant or
field before 1.0 is allowed within a minor version.

## Using it from another program

Written for the `horned-reasoner` adapter (TASK-335); checked against the source on 2026-12-07.

### Depending on it

Package `pellet-rs`, library name `pellet`, AGPL-3.0-only, Rust 1.88. It uses the released
horned-owl 7.0 and horned-catalog 2.0; a caller redirecting them with `[patch]` must patch both.
pellet-rs compiling against a patched horned-owl is not tested here.

### Calls

| Want | Call |
|---|---|
| classify once | `classify_with(&ontology, options)`, any horned-owl `Ontology<A>` |
| keep a session | `PelletReasoner::with_options(SetOntology<A>, options)`; `insert`, `remove`, `flush` |
| consistency | `PelletReasoner::is_consistent()`; or `classify` failing with `Error::Inconsistent` |
| classes and hierarchy | `ClassHierarchy::classes`, `unsatisfiable`, `subsumers`, `subclasses`, `equivalents` |
| realisation | `ClassHierarchy::individuals`, `types`, `instances` |
| property values, instances of an expression, entailed same or different individuals | `PelletReasoner` only: `property_values`, `data_property_values`, `has_property_value`, `instances`, `is_instance_of`, `same_individuals`, ... |
| property hierarchies, domains, ranges | `classify_properties_with` (a classification of its own; not on `PelletReasoner`) |
| justifications | `explain`, `explain_all` (inconsistency, unsatisfiability, subclass, class assertion) |

- The property hierarchies (super, sub, equivalent and inverse properties) come from the
  property axioms alone: `SubObjectPropertyOf` between two properties, `EquivalentObjectProperties`,
  `InverseObjectProperties`, `SymmetricObjectProperty`, `SubDataPropertyOf`,
  `EquivalentDataProperties` and the built-in top and bottom properties. What class axioms,
  assertions, rules, domains, ranges or the other property axioms (chains, characteristics,
  disjointness) entail about one property being below another is not looked for: a property that
  class axioms leave empty (`SubClassOf(ObjectSomeValuesFrom(:p owl:Thing) owl:Nothing)`) is not
  reported equivalent to `owl:bottomObjectProperty`, and an inconsistent ontology has the same
  hierarchies as its property axioms alone. The domains and ranges do use the whole ontology.
- Merge the imports closure first: `Import` components are ignored.
- The reasoner answers for the components it is given. A caller that reads files with horned-owl
  itself must reject an incomplete RDF parse; `syntax` and `imports::load_with_imports` do.
- Iteration over `classes()` and `individuals()` is in no fixed order (sets returned by queries
  are sorted). Both of `owl:Thing` and `owl:Nothing` are classes. Anonymous individuals are not
  reported.
- An inconsistent ontology: see [Inconsistent ontologies](#inconsistent-ontologies).
- With `ArcStr` IRIs `PelletReasoner` is `Send + Sync`; with `RcStr` it is not. The library
  starts no threads and installs no signal handler. Setting the environment variable
  `PELLET_NO_CHAIN_IMPLIED` (a measuring switch) makes answers possibly incomplete.

### Inconsistent ontologies

As Pellet, which throws `InconsistentOntologyException`, pellet-rs does not answer queries of an
ontology with no model (it does not say that everything follows): they fail with
`Error::Inconsistent`. A `ClassHierarchy` therefore always belongs to a consistent ontology.

| Call | On an inconsistent ontology |
|---|---|
| `classify`, `classify_with` | `Err(Error::Inconsistent)` |
| `PelletReasoner::is_consistent` | `Ok(false)` |
| `PelletReasoner::flush`, `warnings` | `Ok` |
| `PelletReasoner::hierarchy`, `is_subclass_of`, `subsumers`, `types`, `instances`, `is_instance_of`, `same_individuals`, `different_individuals`, `is_same_individual`, `is_different_individual`, `property_values`, `data_property_values`, `has_property_value`, `individuals_tsv` | `Err(Error::Inconsistent)`, also for names the ontology lacks |
| `classify_properties`, `classify_properties_with` | `Ok((None, properties))`: the property hierarchies and inverses answer |
| `PropertyHierarchy::domains`, `ranges` | `Err(Error::Inconsistent)` |
| `explain`, `explain_all` (also on `PelletReasoner`) of `Entailment::Inconsistent` (or of `owl:Thing` unsatisfiable) | the justifications of the inconsistency |
| `explain`, `explain_all` of anything else | `Err(Error::Inconsistent)` |
| `expressivity`, `axiom_report` | as for any ontology |

To tell the last two rows apart `explain` and `explain_all` first test the ontology for
consistency, within the same timeout.

### Cancelling and bounding

All through `Options` (start from `Options::default()` and set fields):

- `timeout: Option<Duration>`. Covers one call: loading, classification, realisation.
- `interrupt: Interrupt`. Clone it, `cancel()` from any thread. It stays set until `reset()`.
- `monitor: Option<Arc<dyn ProgressMonitor>>`. Told `Progress` on the reasoning thread; its
  `is_cancelled` also stops the run.

Stopping is cooperative: the run notices at its next check. There is no bound on how long that
takes.

- On `PelletReasoner` the timeout restarts for each classification and each individual query, so
  one query that also has to reclassify can take twice the timeout.
- `PelletReasoner::explain` and `explain_all` take their own `Options`, not the reasoner's.
- A failed query changes nothing: pending changes stay and the next query tries again.

What cannot be stopped or bounded:

- Parsing (horned-owl has no hook).
- `expressivity` and `axiom_report` take no `Options`.
- Queries on a finished `ClassHierarchy` or `PropertyHierarchy`, and `inferred_axioms`.
- Some phases check rarely. Known: a large data `HasKey` overruns a 0.3 s timeout to about 1.4 s
  (TASK-324).
- Memory: there is no limit. Running out aborts the process, as does a stack overflow, and an
  internal error can panic. A caller that must survive these, or needs a hard time limit, runs
  pellet-rs in a child process.

### Errors, unsupported input and giving up

Every failure is a `pellet::Error`; there are no partial results, except from `explain_all`
(below).

| Variant | Meaning |
|---|---|
| `Inconsistent` | the ontology has no model, so the query has no answer (above) |
| `Unsupported(String)` | declined: the reasoner does not handle this ontology or query |
| `Interrupted(Interruption::TimedOut)` | the timeout ran out |
| `Interrupted(Interruption::Cancelled)` | the interrupt or the monitor stopped it |

`Error::interruption()` gives the `Interruption` of the last two, else `None`. The enum is
`#[non_exhaustive]`: match with a wildcard arm.

- An axiom (or part of one) the loader cannot translate declines the whole ontology; nothing is
  dropped silently at this stage. The message names only the first. `axiom_report(&ontology)`
  lists all of them in `unsupported`, with `ignored` for what has no logical content
  (annotations, imports). Its `loaded` counts by kind include unsupported occurrences.
- Some declines come only during reasoning (for example a minimum cardinality too large to
  build, or role chains that are not regular), so an empty `unsupported` does not promise an
  answer.
- Declines (`Unsupported`) are told apart only by message text, which is not stable.
- `explain_all` stopped after finding something returns `Ok`, with `Explanations::stopped` set.
- `explain` returns `Ok(None)` for what is not entailed. Individual and property queries return
  `Ok(None)` for a name the ontology lacks.

**A successful answer is not always complete.** `ClassHierarchy::warnings()` (also
`PelletReasoner::warnings()`, `AxiomReport::warnings`) holds `ComponentKind::Rule` entries whose
`message` starts:

- `rule ignored: ` for a rule Pellet cannot use either; the answer is Pellet's, but does not
  reflect that rule;
- `incomplete: ` for part of a data `HasKey` left out for its size; entailments may be missing.

A caller reporting completeness should treat either as incomplete. One case gives no warning at
all: outside OWL 2 DL, transitivity and property chain axioms of a role that must be simple (in a
cardinality, functional, and so on) are dropped, as Pellet drops them. Check the profile first if
that matters.

The type of a warning (`LoadWarning`, fields `kind` and `message`) and of `expressivity`'s result
(`Expressivity`) are not exported at the crate root: read them, but do not name them.

## Unstable

Everything else. Modules are either `pub(crate)` (`api`, `explanation`, `expressivity`, `fsm`,
`inferred`, `properties`, `rules`, `tbox`) or `pub` but `#[doc(hidden)]`, with a module doc line
saying so, because this crate's own binary, tests and examples use them (`kb`, `tableau`, `terms`,
`reasoner`, `options`, `taxonomy`, `datatypes`, `el`, `prof`, `alloc_profile`). The `pub`
ones may change or go in any release.

## Check

`tests/stable_api.rs` and the doc test in `src/lib.rs` use only the stable items (load, classify,
query, explain, update, version). Do not add unstable imports to them.
