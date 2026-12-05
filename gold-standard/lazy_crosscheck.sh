#!/bin/bash
# Usage: gold-standard/lazy_crosscheck.sh MODE SEED COUNT [AXIOMS [WORKDIR]]
# Cross-check of the lazy rules (TASK-276) on COUNT files from random_lazy.py: `examples/sat_dump`
# with the subsumptions and the instances, run three ways: with the disjunctions (PELLET_LAZY_DOMAINS_MIN too high to
# be met), with the lazy rules (1), and with the lazy rules and no caches. Prints DIFF for each
# ontology where they differ (copied to WORKDIR) and a summary line, which counts the ontologies
# that had a lazy rule at all. A file the disjunctions do not answer in 10 s is counted, not compared.
# Needs `cargo build --release --example sat_dump`. Every run is capped (4 GB, no swap) and timed out.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
BIN=$HERE/../target/release/examples/sat_dump
MODE=$1 SEED=$2 COUNT=$3 AXIOMS=${4:-14}
WORK=${5:-$(mktemp -d)}
D=$WORK/$MODE-$SEED
mkdir -p "$D"
python3 -I "$HERE/random_lazy.py" "$D" "$COUNT" "$SEED" "$AXIOMS" "$MODE" >/dev/null
run() { SAT_DUMP_SUBS=1 SAT_DUMP_TYPES=1 timeout 10 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$BIN" "$1" 2>"$D/err"; }
total=0 diffs=0 skipped=0 lazy=0
for f in "$D"/*.ofn; do
  total=$((total + 1))
  PELLET_LAZY_DOMAINS_MIN=1000000 run "$f" >"$D/out.eager" || { skipped=$((skipped + 1)); continue; }
  PELLET_PROF=1 PELLET_LAZY_DOMAINS_MIN=1 run "$f" >"$D/out.lazy" || echo "error $?" >>"$D/out.lazy"
  grep -Eq 'unfoldings made lazy|[1-9][0-9]* lazy\)' "$D/err" && lazy=$((lazy + 1))
  PELLET_LAZY_DOMAINS_MIN=1 SAT_DUMP_NO_CACHE=1 run "$f" >"$D/out.nocache" || echo "error $?" >>"$D/out.nocache"
  if ! cmp -s "$D/out.eager" "$D/out.lazy" || ! cmp -s "$D/out.eager" "$D/out.nocache"; then
    diffs=$((diffs + 1))
    cp "$f" "$WORK/DIFF-$MODE-$SEED-$(basename "$f")"
    echo "DIFF $f $(cmp -s "$D/out.eager" "$D/out.lazy" || echo lazy) $(cmp -s "$D/out.eager" "$D/out.nocache" || echo nocache) $(grep -h '^error' "$D/out.lazy" "$D/out.nocache" | tr '\n' ' ')"
  fi
done
echo "$MODE seed $SEED: $total files ($lazy with lazy rules), $diffs differ, $skipped skipped (the disjunctions fail or time out)"
