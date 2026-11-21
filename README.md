# pellet-rs

A port of the [Pellet](https://github.com/stardog-union/pellet) OWL 2 reasoner
(Java) to Rust, built on [horned-owl](https://github.com/phillord/horned-owl)
5.0.0. Status: scaffold only; no reasoning yet.

Layout: library crate `pellet` (`src/`), binary `pellet-rs`, module skeleton
mirroring the Pellet packages (see `docs/plan.md`).

## Licence

Copyright (C) the pellet-rs authors. Licensed under the GNU Affero General
Public License v3.0 only (AGPL-3.0-only); see `LICENSE`. pellet-rs is derived
from Pellet, which is AGPL-3.0. Do not copy code from projects with
incompatible licences.
