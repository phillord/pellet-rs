#!/bin/bash
# Usage: [NO_CD=1] gold-standard/classify_crosscheck.sh DIR
# Compares Pellet's classification (gold-standard/TsvBatch.java, one JVM in one capped container)
# with `pellet-rs classify --format tsv` on every DIR/*.ofn, e.g. those written by random_alc.py
# (TASK-24). The TSV is PelletTsv's. A file Pellet cannot load or that takes over 60 s is
# `error ...`; one pellet-rs declines (exit 2) is `unsupported`, a timeout (60 s) `error timeout`.
# NO_CD=1 runs Pellet with USE_CD_CLASSIFICATION off, the path pellet-rs ports so far (TASK-71 adds the rest).
# Prints the number of ontologies and the diff of the two outputs (empty when they agree);
# the outputs stay in DIR/pellet.out and DIR/rust.out. Needs a release build (`cargo build --release`).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=$(readlink -f "$1")
cd "$DIR"
files=$(ls *.ofn | sort)
pj_docker 0 "NO_CD=${NO_CD:-}; 
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls PelletTsv TsvBatch) || exit 1
  java -Xmx2g \${NO_CD:+-Dpellet.noCD=true} -cp '/tmp/cls:$LIB/*' TsvBatch \$(ls /t/*.ofn | sort)" -v "$HERE":/h -v "$DIR":/t >pellet.out 2>pellet.err
sed -i 's|^FILE\t/t/|FILE\t|' pellet.out
(cd "$HERE/.." && cargo build --release --bin pellet-rs 2>/dev/null)
for f in $files; do
  printf 'FILE\t%s\n' "$f"
  rc=0
  timeout 60 "$HERE/../target/release/pellet-rs" classify --format tsv "$DIR/$f" 2>/dev/null || rc=$?
  case $rc in
    0) ;;
    2) echo unsupported ;;
    124) printf 'error\ttimeout\n' ;;
    *) printf 'error\tfailed\n' ;;
  esac
done >rust.out
echo "$(echo "$files" | wc -l) ontologies"
diff pellet.out rust.out
