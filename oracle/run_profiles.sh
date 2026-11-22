#!/bin/bash
# Usage: oracle/run_profiles.sh [ID_PREFIX]
# Runs oracle/PelletProfile.java (Pellet's isEL plus the OWL API EL/QL/RL/DL profile verdicts) over
# every manifest entry with a file under corpus/data, writing corpus/data/oracle/profiles/<id>.tsv.
# Imports are followed, resolved only from corpus/data/imports/catalog.xml (corpus/fetch_imports.py); no network.
# Resumable, serial, one JVM at a time (java -Xmx4g inside docker --memory=6g --memory-swap=6g).
# Failures go to corpus/data/oracle/profiles/failures.tsv (id, status, seconds, detail).
# Env: TIMEOUT (default 180 s), MIN_AVAIL_MB (default 6144), PELLET_JAVA.
set -u; n=0
HERE=$(cd "$(dirname "$0")" && pwd)
CORPUS=$HERE/../corpus
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
TIMEOUT=${TIMEOUT:-180}
MIN_AVAIL_MB=${MIN_AVAIL_MB:-6144}
DATA=$(readlink -f "$CORPUS/data")
OUT=$DATA/oracle/profiles
CLS=$DATA/oracle/.cls
LIB=/pj/src/cli/target/pelletcli/lib
FAIL=$OUT/failures.tsv
mkdir -p "$OUT" "$CLS"; touch "$FAIL"

avail() { awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo; }
docker run --rm --network none --memory=6g --memory-swap=6g -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PJ":/pj -v "$HERE":/h -v "$CLS":/cls -w /tmp --entrypoint sh maven:3.6-jdk-8 \
  -c "javac -nowarn -cp '$LIB/*' -d /cls /h/LocalImports.java /h/PelletProfile.java" || { echo "compile failed" >&2; exit 1; }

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
  [ "$(avail)" -lt "$MIN_AVAIL_MB" ] && { echo "low memory before $id" >&2; exit 1; }
  mkdir -p "$(dirname "$tsv")"; t0=$(date +%s)
  NAME=pellet-profile-run-$$-$((++n))
  timeout -k 10 "$TIMEOUT" docker run --rm --network none --name "$NAME" --memory=6g --memory-swap=6g -u "$(id -u):$(id -g)" -e HOME=/tmp \
    -v "$PJ":/pj -v "$DATA":/d:ro -v "$CLS":/cls -w /tmp --entrypoint sh maven:3.6-jdk-8 \
    -c "java -Xmx4g -Dimports.catalog=/d/imports/catalog.xml -cp '/cls:$LIB/*' PelletProfile '/d/$path'" >"$tsv.part" 2>"$tsv.err"
  rc=$?; dt=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ] && [ -s "$tsv.part" ]; then
    mv "$tsv.part" "$tsv"; rm -f "$tsv.err"
  else
    docker kill "$NAME" >/dev/null 2>&1
    detail=$(grep -v '^\s*at ' "$tsv.err" | grep -iE 'exception|error|outofmemory' | head -1 | tr '\t' ' ')
    printf '%s\t%s\t%s\t%s (rc=%s)\n' "$id" "$([ $rc -eq 124 ] && echo timeout || echo error)" "$dt" "$detail" "$rc" >>"$FAIL"
    rm -f "$tsv.part" "$tsv.err"
  fi
  echo "$id rc=$rc ${dt}s" >&2
done <<<"$ids"
