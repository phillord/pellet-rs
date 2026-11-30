#!/bin/bash
# Usage: gold-standard/tableau_crosscheck.sh GEN MODE SEED COUNT [MAX_AXIOMS [WORKDIR]]
# Compares `pellet-rs classify --format tsv` with the pairwise tableau check (examples/tableau_classify.rs)
# on COUNT files from random_GEN.py (GEN `el` or `alc`; MODE as there, e.g. `top`; TASK-258). Prints
#   CD-only FILE            differs, but `classify --no-cd` agrees with the tableau: the useCD placement of
#                           completely defined classes (docs/deviations.md, TASK-235, a port of Pellet);
#   inconsistent-ok FILE    classify says `consistent false` and the tableau finds every class unsatisfiable;
#   DIFF FILE               anything else (a finding).
# Needs `cargo build --release --bin pellet-rs --example tableau_classify`. Every run is capped (4 GB, no swap, 60 s).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
BIN=$HERE/../target/release
G=$1 M=$2 SEED=$3 N=$4 MAXAX=${5:-7}
D=${6:-$(mktemp -d)}/$G-$M-$SEED
rm -rf "$D"; mkdir -p "$D"
python3 -I "$HERE/random_$G.py" "$D" "$N" "$SEED" "$MAXAX" "$M" >/dev/null
cap() { timeout 60 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$@" 2>/dev/null; }
# classify's TSV without the consistency line and without `sub C owl:Thing` (tableau_classify omits both)
tsv() { cap "$BIN/pellet-rs" classify --format tsv "$@" |
  awk -F'\t' '$1!="consistent" && !($1=="sub" && $3 ~ /owl#Thing$/ && $2 !~ /owl#Thing$/)' | sort; }
n=0 d=0 u=0
for f in "$D"/*.ofn; do
  n=$((n + 1))
  tsv "$f" >"$f.a"
  cap "$BIN/examples/tableau_classify" "$f" | grep -v '^FILE' | sort >"$f.b"
  if cap "$BIN/pellet-rs" classify --format tsv "$f" | grep -qx 'consistent	false'; then
    if [ "$(grep -c '^unsat' "$f.b")" = "$(grep -c 'Declaration(Class' "$f")" ]; then echo "inconsistent-ok $f"
    else u=$((u + 1)); echo "DIFF $f"; fi
  elif ! cmp -s "$f.a" "$f.b"; then
    d=$((d + 1))
    tsv --no-cd "$f" >"$f.c"
    if cmp -s "$f.c" "$f.b"; then echo "CD-only $f"; else u=$((u + 1)); echo "DIFF $f"; fi
  fi
done
echo "$G $M seed $SEED: $n files, $d differ from the tableau ($u not explained)"
