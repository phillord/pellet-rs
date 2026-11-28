#!/bin/bash
# Usage: gold-standard/explain_crosscheck.sh DIR [PYTHON_ARGS...]
# TASK-147: compares the justifications of Pellet (gold-standard/ExplainBatch.java: getUnsatisfiableExplanations and
# getSubClassExplanations, glass box and black box, one JVM in one capped container) with `pellet-rs explain --all`
# (glass box, and --black-box) on every DIR/*.ofn, e.g. those written by random_alc.py. Prints a summary and every
# difference (gold-standard/explain_compare.py); the Pellet output stays in DIR/explain-pellet.out. Needs a release build.
# Pellet's glass box is compared with pellet-rs's glass box, its black box with pellet-rs's black box; each Pellet
# call is capped at 30 s and the container at 10 minutes.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=$(readlink -f "$1"); shift
cd "$DIR"
files=$(ls *.ofn | sort)
NAME=explain-xcheck-$$
trap 'docker kill $NAME >/dev/null 2>&1 || true' EXIT
pj_docker 600 "
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls ExplainBatch) || exit 1
  java -Xmx2g -cp '/tmp/cls:$LIB/*' ExplainBatch \$(ls /t/*.ofn | sort)" --name "$NAME" -v "$HERE":/h -v "$DIR":/t >explain-pellet.out 2>explain-pellet.err || echo "Pellet run failed or timed out (see explain-pellet.err)"
sed -i 's|^FILE\t/t/|FILE\t|' explain-pellet.out
(cd "$HERE/.." && cargo build --release --bin pellet-rs 2>/dev/null)
exec python3 -I "$HERE/explain_compare.py" "$HERE/../target/release/pellet-rs" "$DIR" "$@"
