#!/bin/bash
# Usage: [NO_CD=1] gold-standard/classify_crosscheck.sh DIR
# Compares Pellet's classification (gold-standard/TsvBatch.java, one JVM in one capped container)
# with `pellet-rs classify --format tsv` on every DIR/*.ofn (or DIR/$PATTERN), e.g. those written by random_alc.py
# (TASK-24). The TSV is PelletTsv's. A file Pellet cannot load or that takes over 60 s is
# `error ...`; one pellet-rs declines (exit 6) is `unsupported`, a timeout (60 s) `error timeout`.
# NO_CD=1 runs Pellet with USE_CD_CLASSIFICATION off, and pellet-rs with --no-cd (both default to CD on).
# Prints the number of ontologies and the diff of the two outputs (empty when they agree);
# the outputs stay in DIR/pellet.out and DIR/rust.out. Needs a release build (`cargo build --release`).
# TSV_CLASS (default PelletTsv) and RUST_COMMAND (default `classify --format tsv`) choose what is compared;
# properties_crosscheck.sh sets them for the property hierarchies (TASK-27).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=$(readlink -f "$1")
TSV_CLASS=${TSV_CLASS:-PelletTsv}
RUST_COMMAND=${RUST_COMMAND:-classify --format tsv ${NO_CD:+--no-cd}}
cd "$DIR"
PATTERN=${PATTERN:-*.ofn}   # e.g. PATTERN='*.owl'
files=$(ls $PATTERN | LC_ALL=C sort)   # C order, as the container's `ls | sort`
pj_docker 0 "NO_CD=${NO_CD:-}; 
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls PelletTsv PropertyTsv AboxTsv TsvBatch) || exit 1
  java -Xmx2g -Dtsv.main=$TSV_CLASS \${NO_CD:+-Dpellet.noCD=true} -cp '/tmp/cls:$LIB/*' TsvBatch \$(ls /t/$PATTERN | sort)" -v "$HERE":/h -v "$DIR":/t >pellet.out 2>pellet.err
sed -i 's|^FILE\t/t/|FILE\t|' pellet.out
(cd "$HERE/.." && cargo build --release --bin pellet-rs 2>/dev/null)
for f in $files; do
  printf 'FILE\t%s\n' "$f"
  rc=0
  timeout 60 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$HERE/../target/release/pellet-rs" $RUST_COMMAND "$DIR/$f" 2>/dev/null || rc=$?
  case $rc in
    0) ;;
    6) echo unsupported ;;
    124) printf 'error\ttimeout\n' ;;
    *) printf 'error\tfailed\n' ;;
  esac
done >rust.out
echo "$(echo "$files" | wc -l) ontologies"
diff pellet.out rust.out
