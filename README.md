# pellet-rs

A port of the [Pellet](https://github.com/stardog-union/pellet) OWL 2 reasoner
(Java) to Rust, built on [horned-owl](https://github.com/phillord/horned-owl)
5.0.0. Status: EL ontologies are classified with the EL fast path, other ontologies
without individuals, nominals or datatypes with the tableau (top-down search with told
subsumers; `pellet::classify`, `pellet::PelletReasoner`, and the `pellet-rs classify` (and `pellet-rs axioms`, which reports loaded, ignored and unsupported axioms) and
`consistency` commands; `pellet::classify_properties` and `pellet-rs properties` give the property
hierarchies, inverses, domains and ranges). What neither handles is declined, not answered.

`ClassHierarchy::inferred_axioms` gives what a classification entails (subclass, equivalent
class and class assertion axioms) as horned-owl axioms to serialise, and `inferred_ontology`
the same with declarations. `docs/api.md` says which API is stable, how to bound or cancel a run
and how unsupported input is reported.

Layout: library crate `pellet` (`src/`), binary `pellet-rs`, modules mirroring
the Pellet packages (see `docs/plan.md` and `docs/architecture.md`). Tests,
the conformance runner and the gold standard are described in `corpus/README.md`,
`conformance/README.md` and `docs/gold-standard.md`.

## Licence

Copyright (C) the pellet-rs authors. Licensed under the GNU Affero General
Public License v3.0 only (AGPL-3.0-only); see `LICENSE`. pellet-rs is derived
from Pellet, which is AGPL-3.0. Do not copy code from projects with
incompatible licences.
