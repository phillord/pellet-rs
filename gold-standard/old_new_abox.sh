#!/bin/bash
# Usage: gold-standard/old_new_abox.sh OLD_PELLET_RS NEW_PELLET_RS MODE COUNT SEED MAX_AXIOMS [WORKDIR]
# Like `option_crosscheck.py old-new`, for the individual queries (TASK-166): writes COUNT random ontologies
# with random_alc.py (MODE, SEED, MAX_AXIOMS as there; an individual mode such as shoiq, merge,
# data or dataf), runs `pellet-rs individuals --tsv` of both builds on each, and prints DIFF for each
# ontology where the output or the exit code differs (copied to WORKDIR). A file the old build does not
# answer in 20 s is counted, not compared. Every run is capped (4 GB, no swap) and timed out.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OLD=$(readlink -f "$1") NEW=$(readlink -f "$2") MODE=$3 COUNT=$4 SEED=$5 MAXAX=$6
WORK=${7:-$(mktemp -d)}
mkdir -p "$WORK"
D=$WORK/$MODE-$SEED
rm -rf "$D"
python3 -I "$HERE/random_alc.py" "$D" "$COUNT" "$SEED" "$MAXAX" "$MODE" >/dev/null
capped() { timeout 20 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$@" 2>/dev/null; }
total=0 diffs=0 skipped=0
for f in "$D"/*.ofn; do
  total=$((total + 1))
  capped "$OLD" individuals --tsv "$f" >"$D/out.old"
  old_rc=$?
  if [ $old_rc -ge 124 ]; then skipped=$((skipped + 1)); continue; fi
  capped "$NEW" individuals --tsv "$f" >"$D/out.new"
  new_rc=$?
  if [ $old_rc != $new_rc ] || ! cmp -s "$D/out.old" "$D/out.new"; then
    diffs=$((diffs + 1))
    cp "$f" "$WORK/DIFF-$MODE-$SEED-$(basename "$f")"
    echo "DIFF $f (exit $old_rc, $new_rc)"
  fi
done
echo "$MODE seed $SEED: $total files, $diffs differ, $skipped skipped (old build timed out)"
