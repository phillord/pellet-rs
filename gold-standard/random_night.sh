#!/bin/bash
# Usage: gold-standard/random_night.sh SEED WORKDIR MODE:SIZE:COUNT...   (TASK-209)
# The random satisfiability cross-check of the night job: for each spec, COUNT ontologies of random_alc.py
# MODE with at most SIZE axioms, compared with Pellet by sat_crosscheck.sh (every pellet-rs run capped at 4 GB,
# no swap, 30 s; Pellet in one capped container). Prints one summary line per spec,
#   random MODE SIZE: N ontologies, D differ
# (the line bench/night.py parses); the directory of a spec with differences is kept in WORKDIR, the others are removed.
# For finkey and pigkey Pellet misses what the tableau finds, so every ontology is also put to HermiT
# (hermit_check.py --all) and D counts those where HermiT does not agree with the tableau, or gives no answer.
# Needs a release build of examples/sat_dump. Always exits 0 unless a script fails; the counts are the result.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
SEED=$1 WORK=$2; shift 2
mkdir -p "$WORK"
for spec in "$@"; do
  IFS=: read -r mode size count <<<"$spec"
  d=$WORK/$mode-$size
  rm -rf "$d"; mkdir -p "$d"
  python3 -I "$HERE/random_alc.py" "$d" "$count" "$SEED" "$size" "$mode" >/dev/null || { echo "random $mode $size: generator failed"; exit 1; }
  # sat_crosscheck.sh exits with diff's status, so it is its first line that says it got to the end
  "$HERE/sat_crosscheck.sh" "$d" >"$d/summary.txt" 2>"$d/crosscheck.err"
  n= word=
  read -r n word _ <"$d/summary.txt"
  [ "$word" = ontologies ] || { echo "random $mode $size: crosscheck failed, see $d/crosscheck.err"; exit 1; }
  # per-file blocks (a FILE line starts each) that differ, listed in differing.txt between Pellet and pellet-rs
  diffs=$(python3 -I - "$d/pellet.out" "$d/rust.out" 2>"$d/differing.txt" <<'PY'
import sys
def blocks(path):
    out, cur = {}, None
    for line in open(path):
        if line.startswith("FILE\t"):
            cur = line.split("\t", 1)[1].strip(); out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return out
a, b = blocks(sys.argv[1]), blocks(sys.argv[2])
bad = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
print(len(bad)); print(*bad, file=sys.stderr)
PY
  )
  case $mode in finkey | pigkey)
    python3 -I "$HERE/hermit_check.py" --all "$d" >"$d/hermit.txt" 2>"$d/hermit.err" || { echo "random $mode $size: hermit_check failed, see $d/hermit.err"; exit 1; }
    echo "  differ from Pellet: $diffs; $(tail -n 1 "$d/hermit.txt")"
    diffs=$(python3 -I -c 'import ast, sys; c = ast.literal_eval(sys.argv[1]); c.pop("agrees with the tableau"); print(sum(c.values()))' "$(tail -n 1 "$d/hermit.txt")") ;;
  esac
  echo "random $mode $size: $n ontologies, $diffs differ"
  if [ "$diffs" = 0 ]; then rm -rf "$d"; else echo "  kept $d"; fi
done
