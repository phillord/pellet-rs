#!/bin/bash
# Usage: gold-standard/run_profiles.sh [ID_PREFIX]
# Runs gold-standard/PelletProfile.java (Pellet's isEL plus the OWL API EL/QL/RL/DL profile verdicts) over
# every manifest entry with a file under corpus/data, writing corpus/data/gold-standard/profiles/<id>.tsv.
# Imports are followed, resolved only from corpus/data/imports/catalog.xml (corpus/fetch_imports.py); no network.
# Resumable, serial, one JVM at a time (java -Xmx4g inside docker --memory=6g --memory-swap=6g).
# Failures go to corpus/data/gold-standard/profiles/failures.tsv (id, status, seconds, detail).
# Env: TIMEOUT (default 180 s), MIN_AVAIL_MB (default 6144), PELLET_JAVA.
set -u; n=0
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
CORPUS=$HERE/../corpus
TIMEOUT=${TIMEOUT:-180}
MIN_AVAIL_MB=${MIN_AVAIL_MB:-6144}
DATA=$(readlink -f "$CORPUS/data")
OUT=$DATA/gold-standard/profiles
CLS=$DATA/gold-standard/.cls
FAIL=$OUT/failures.tsv
mkdir -p "$OUT" "$CLS"; touch "$FAIL"


pj_compile PelletProfile || { echo "compile failed" >&2; exit 1; }

ids=$(python3 - "$CORPUS/manifest.json" "${1:-}" <<'P'
import json,sys
for e in json.load(open(sys.argv[1]))['entries']:
    if e['root']=='data' and e['id'].startswith(sys.argv[2]):
        print(e['id'], e['path'])
P
)
while read -r id path; do
  [ -z "$id" ] && continue
  tsv=$OUT/$id.tsv
  [ -s "$tsv" ] && continue
  cut -f1 "$FAIL" | grep -qxF "$id" && continue
  [ "$(avail_mb)" -lt "$MIN_AVAIL_MB" ] && { echo "low memory before $id" >&2; exit 1; }
  mkdir -p "$(dirname "$tsv")"; t0=$(date +%s)
  NAME=pellet-profile-run-$$-$((++n))
  pj_run_class "$NAME" "$TIMEOUT" PelletProfile "$path" "$tsv"
  rc=$?; dt=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ] && [ -s "$tsv.part" ]; then
    mv "$tsv.part" "$tsv"; rm -f "$tsv.err"
  else
    record_failure "$NAME" "$FAIL" "$id" "$([ $rc -eq 124 ] && echo timeout || echo error)" "$dt" "$rc" "$(fail_detail "$tsv.err")"
    rm -f "$tsv.part" "$tsv.err"
  fi
  echo "$id rc=$rc ${dt}s" >&2
done <<<"$ids"
