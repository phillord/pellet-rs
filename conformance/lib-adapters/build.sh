#!/bin/sh
# Build the library-API adapters (rustdl, whelk) against the local clones in reasoners/.
# The manifests reach the clones through the symlink `reasoners` made here, so that the same
# paths work from pellet-rs/main and from a feature worktree. The clones are only read.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$here
while [ ! -d "$root/rustdl" ] || [ ! -d "$root/whelk-rs" ]; do
    [ "$root" != / ] || { echo "cannot find the reasoners/ directory above $here" >&2; exit 1; }
    root=$(dirname "$root")
done
ln -sfn "$root" "$here/reasoners"
for r in rustdl whelk; do
    cargo build --release --locked --manifest-path "$here/$r/Cargo.toml"
done
