# pellet-rs

A port of the [Pellet](https://github.com/stardog-union/pellet) OWL 2 reasoner
(Java) to Rust, built on [horned-owl](https://github.com/phillord/horned-owl)
(its devel branch, pinned by commit in `Cargo.toml`).

Status: EL ontologies are classified with the EL fast path, all others (individuals,
nominals, datatypes and SWRL rules included) with the tableau, which also realises the
individuals. The library entry points are `pellet::classify`, `pellet::PelletReasoner`
(individual queries, incremental change), `pellet::classify_properties` (property
hierarchies, inverses, domains and ranges) and `pellet::explain`. The `pellet-rs` command
has `classify`, `realize`, `consistency`, `individuals`, `properties`, `explain`,
`expressivity` and `axioms` (which reports loaded, ignored and unsupported axioms).

What it does not handle is declined, not answered: for example SWRL rules with data
property, data range or built-in atoms, datatypes it does not know, some uses of
`owl:topDataProperty` and role chains that are not regular. An answer can still carry
warnings that it is incomplete (`docs/api.md`). Differences from Pellet are listed in
`docs/deviations.md`.

`ClassHierarchy::inferred_axioms` gives what a classification entails (subclass, equivalent
class and class assertion axioms) as horned-owl axioms to serialise, and `inferred_ontology`
the same with declarations. `docs/api.md` says which API is stable, how to bound or cancel a run
and how unsupported input is reported.

Layout: library crate `pellet` (`src/`), binary `pellet-rs`, modules mirroring
the Pellet packages (see `docs/plan.md` and `docs/architecture.md`). Tests,
the conformance runner and the gold standard are described in `corpus/README.md`,
`conformance/README.md` and `docs/gold-standard.md`.

## Licence

Copyright (c) 2026 Phillip Lord and Newcastle University. Licensed under the GNU
Affero General Public License v3.0 only (AGPL-3.0-only); see `LICENSE`.
pellet-rs is derived from Pellet, Copyright (c) Clark & Parsia, LLC; `NOTICE`
has Pellet's copyright and MIT notices and says that it has been modified. Do
not copy code from projects with incompatible licences.
