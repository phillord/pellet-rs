#!/bin/bash
# Usage: gold-standard/sat_crosscheck.sh DIR
# Compares Pellet (gold-standard/SatBatch.java, one JVM in one capped container) with the tableau
# (examples/sat_dump.rs) on every DIR/*.ofn, e.g. those written by random_alc.py.
# Prints the number of ontologies and the diff of the two outputs (empty when they agree; a
# timeout, 30 s, is `error timeout` on either side);
# the outputs stay in DIR/pellet.out and DIR/rust.out. Needs a release build.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=$(readlink -f "$1")
cd "$DIR"
files=$(ls *.ofn | sort)
pj_docker 0 "
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls SatBatch) || exit 1
  java -Xmx2g -cp '/tmp/cls:$LIB/*' SatBatch \$(ls /t/*.ofn | sort)" -v "$HERE":/h -v "$DIR":/t >pellet.out 2>pellet.err
sed -i 's|^FILE\t/t/|FILE\t|' pellet.out
(cd "$HERE/.." && cargo build --release --example sat_dump 2>/dev/null)
# One process per file, 30 s each like SatBatch, so a loop in the tableau is reported, not fatal.
for f in $files; do
  timeout 30 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
    "$HERE/../target/release/examples/sat_dump" "$DIR/$f" 2>/dev/null ||
    printf 'FILE\t%s/%s\nerror\t%s\n' "$DIR" "$f" "$([ $? -eq 124 ] && echo timeout || echo failed)"
done | sed "s|^FILE\t$DIR/|FILE\t|" >rust.out
echo "$(echo "$files" | wc -l) ontologies"
diff pellet.out rust.out
