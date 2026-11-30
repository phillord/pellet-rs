#!/bin/bash
# Usage: gold-standard/cache_crosscheck.sh MODE COUNT SEED MAX_AXIOMS [WORKDIR]
# Cached against uncached (TASK-217): writes COUNT random ontologies with random_alc.py, runs
# `examples/sat_dump` on each with the concept caches on and with SAT_DUMP_NO_CACHE=1, and prints
# DIFF for each ontology where the output differs (copied to WORKDIR/DIFF-MODE-SEED-NAME.ofn). A
# file where either run fails or takes over 10 s is counted, not compared. The uncached run is the
# reference, so a difference is a cache hazard; set PELLET_LAZY_DOMAINS_MIN=1 to reach the lazy
# domains on small ontologies. The output includes every subsumption between two classes
# (SAT_DUMP_SUBS=1, asked after the satisfiability tests, TASK-174). Every run is capped (4 GB, no swap) and timed out. Needs a release
# build of the example.
set -u
export SAT_DUMP_SUBS=1
HERE=$(cd "$(dirname "$0")" && pwd)
BIN=$HERE/../target/release/examples/sat_dump
MODE=$1 COUNT=$2 SEED=$3 MAXAX=$4
WORK=${5:-$(mktemp -d)}
mkdir -p "$WORK"
D=$WORK/$MODE-$SEED
rm -rf "$D"
python3 -I "$HERE/random_alc.py" "$D" "$COUNT" "$SEED" "$MAXAX" "$MODE" >/dev/null
capped() { timeout 10 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$@" 2>/dev/null; }
total=0 diffs=0 skipped=0
for f in "$D"/*.ofn; do
  total=$((total + 1))
  SAT_DUMP_NO_CACHE=1 capped "$BIN" "$f" >"$D/out.nocache" || { skipped=$((skipped + 1)); continue; }
  capped "$BIN" "$f" >"$D/out.cache" || { skipped=$((skipped + 1)); continue; }
  if ! cmp -s "$D/out.nocache" "$D/out.cache"; then
    diffs=$((diffs + 1))
    cp "$f" "$WORK/DIFF-$MODE-$SEED-$(basename "$f")"
    echo "DIFF $f"
  fi
done
echo "$MODE seed $SEED: $total files, $diffs differ, $skipped skipped (either run failed or timed out)"
