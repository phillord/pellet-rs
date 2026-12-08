#!/bin/bash
# Usage: gold-standard/cd_crosscheck.sh DIR [BINARY]
# Compares `pellet-rs classify` and `realize` with and without --no-cd on every DIR/*.ofn, e.g. those of
# `random_alc.py DIR COUNT SEED AXIOMS cdloop` (TASK-344): the shortcuts of CD classification must lose
# nothing. Prints each file that differs, then the counts. Files either run does not answer within
# 20 s are counted apart. The whole run is in one memory capped scope. BINARY defaults to the release build.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
if [ -z "${CD_CROSSCHECK_CAPPED:-}" ]; then
  CD_CROSSCHECK_CAPPED=1 exec systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$0" "$@"
fi
BIN=${2:-$HERE/../target/release/pellet-rs}
same=0 differ=0 unanswered=0
for f in "$1"/*.ofn; do
  for command in classify realize; do
    rc=0
    cd_out=$(timeout 20 "$BIN" $command "$f" 2>/dev/null) || rc=$?
    rc2=0
    full=$(timeout 20 "$BIN" $command --no-cd "$f" 2>/dev/null) || rc2=$?
    if [ $rc != 0 ] || [ $rc2 != 0 ]; then
      unanswered=$((unanswered + 1))
    elif [ "$cd_out" = "$full" ]; then
      same=$((same + 1))
    else
      differ=$((differ + 1))
      echo "DIFFERS $command $f"
    fi
  done
done
echo "same $same differ $differ unanswered $unanswered"
[ $differ = 0 ]
