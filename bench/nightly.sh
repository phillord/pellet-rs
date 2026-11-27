#!/usr/bin/env bash
# Entry point for the night job (TASK-187); modelled on horned-owl's nightly-bench.sh.
# All arguments go to `night.py run`, e.g. `bench/nightly.sh --profile overnight` (TASK-77).
# Cron runs with a minimal PATH, so pick up cargo and systemd's user bus.
set -euo pipefail
. "$HOME/.cargo/env"
export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}"
cd "$(dirname "${BASH_SOURCE[0]}")/.."
cargo build --release --bin pellet-rs --quiet  # the bench binary is the one at this revision
cargo test --release --no-run --quiet 2>/dev/null  # compile the test binaries now, not inside a stage budget
exec python3 bench/night.py run --wait-backup 60 "$@"
