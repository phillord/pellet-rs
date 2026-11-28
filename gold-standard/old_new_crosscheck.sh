#!/bin/bash
# Usage: gold-standard/old_new_crosscheck.sh OLD_SAT_DUMP NEW_SAT_DUMP MODE COUNT SEED MAX_AXIOMS [WORKDIR]
# Cross-check of two builds of the tableau (before and after a change, TASK-188 and TASK-215): writes
# COUNT random ontologies with random_alc.py (MODE, SEED, MAX_AXIOMS as there), runs both
# `examples/sat_dump` binaries on each, and prints DIFF for each ontology where the output differs
# (copied to WORKDIR/DIFF-MODE-SEED-NAME.ofn; WORKDIR defaults to a fresh temporary directory).
# A file the old build does not answer in 10 s is counted, not compared. Prints a summary line.
# Whichever build is right is then a question for Pellet: copy the DIFF files to a directory and run
# gold-standard/sat_crosscheck.sh on it (and hermit_check.py), then `gold-standard/reduce_diff.py`
# to shrink one. Build the old binary in a throwaway worktree of the old commit (its own target
# directory) and copy `target/release/examples/sat_dump` out; set PELLET_LAZY_DOMAINS_MIN=1 for
# both to make the lazy domains reachable on small ontologies.
# Every run is capped (4 GB, no swap) and timed out, as the tableau can loop or grow.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OLD=$(readlink -f "$1") NEW=$(readlink -f "$2") MODE=$3 COUNT=$4 SEED=$5 MAXAX=$6
WORK=${7:-$(mktemp -d)}
mkdir -p "$WORK"
D=$WORK/$MODE-$SEED
rm -rf "$D"
python3 -I "$HERE/random_alc.py" "$D" "$COUNT" "$SEED" "$MAXAX" "$MODE" >/dev/null
capped() { timeout 10 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$@" 2>/dev/null; }
total=0 diffs=0 skipped=0
for f in "$D"/*.ofn; do
  total=$((total + 1))
  capped "$OLD" "$f" >"$D/out.old" || { skipped=$((skipped + 1)); continue; }
  capped "$NEW" "$f" >"$D/out.new" || echo "error $?" >"$D/out.new"
  if ! cmp -s "$D/out.old" "$D/out.new"; then
    diffs=$((diffs + 1))
    cp "$f" "$WORK/DIFF-$MODE-$SEED-$(basename "$f")"
    echo "DIFF $f"
  fi
done
echo "$MODE seed $SEED: $total files, $diffs differ, $skipped skipped (old build failed or timed out)"
