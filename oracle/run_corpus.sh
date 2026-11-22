#!/bin/bash
# Usage: oracle/run_corpus.sh [ID_PREFIX]
# Runs the Pellet oracle over every `kind = "oracle"` manifest entry lacking a TSV, writing
# corpus/data/oracle/<id>.tsv (the path the conformance runner reads). Resumable (skips existing
# TSVs), strictly serial, one capped JVM at a time (java -Xmx$XMX inside docker --memory=6g, no swap).
# Failures go to corpus/data/oracle/failures.tsv (id, status, seconds, detail); no TSV is left for
# them. Entries already listed there are retried only if FORCE_RETRY=1. Summary: oracle/summary.txt.
# Imports resolve only from corpus/data/imports/catalog.xml (corpus/fetch_imports.py); no network.
# Env: TIMEOUT (default 300 s), MEM (docker cap, default 6g), XMX (default 4g), MIN_AVAIL_MB (default 6144),
# PELLET_JAVA. With FORCE_RETRY=1 a retried id's old failures.tsv line is replaced.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
CORPUS=$HERE/../corpus
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
TIMEOUT=${TIMEOUT:-300}
MIN_AVAIL_MB=${MIN_AVAIL_MB:-6144}
MEM=${MEM:-6g}
XMX=${XMX:-4g}
OUT=$CORPUS/data/oracle
DATA=$(readlink -f "$CORPUS/data")
CLS=$OUT/.cls
LIB=/pj/src/cli/target/pelletcli/lib
FAIL=$OUT/failures.tsv
SUMMARY=$OUT/summary.txt
mkdir -p "$OUT/corpus" "$CLS"; touch "$FAIL"

avail() { awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo; }
dk() { docker run --rm --network none --name "$NAME" --memory=$MEM --memory-swap=$MEM -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PJ":/pj -v "$HERE":/h -v "$DATA":/d:ro -v "$CLS":/cls -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "$1"; }

NAME=pellet-oracle-compile
dk "javac -nowarn -cp '$LIB/*' -d /cls /h/LocalImports.java /h/PelletTsv.java" || { echo "compile failed" >&2; exit 1; }

ids=$(python3 - "$CORPUS/manifest.json" "${1:-}" <<'P'
import json,sys
for e in json.load(open(sys.argv[1]))['entries']:
    if e.get('expected',{}).get('kind')=='oracle' and e['root']=='data' and e['id'].startswith(sys.argv[2]):
        print(e['id'], e['path'])
P
)
START=$(date +%s); ok=0; to=0; err=0; mem=0; skip=0; stopped=""
while read -r id path; do
  [ -z "$id" ] && continue
  tsv=$OUT/$id.tsv
  if [ -s "$tsv" ]; then skip=$((skip+1)); continue; fi
  if [ "${FORCE_RETRY:-0}" != 1 ] && cut -f1 "$FAIL" | grep -qxF "$id"; then skip=$((skip+1)); continue; fi
  a=$(avail)
  if [ "$a" -lt "$MIN_AVAIL_MB" ]; then stopped="available ${a} MB < $MIN_AVAIL_MB before $id"; break; fi
  NAME=pellet-oracle-run
  if [ "${FORCE_RETRY:-0}" = 1 ]; then grep -vP "^\Q$id\E\t" "$FAIL" >"$FAIL.new"; mv "$FAIL.new" "$FAIL"; fi
  t0=$(date +%s)
  mkdir -p "$(dirname "$tsv")"
  timeout -k 10 "$TIMEOUT" docker run --rm --network none --name "$NAME" --memory=$MEM --memory-swap=$MEM -u "$(id -u):$(id -g)" -e HOME=/tmp \
    -v "$PJ":/pj -v "$DATA":/d:ro -v "$CLS":/cls -w /tmp --entrypoint sh maven:3.6-jdk-8 \
    -c "java -Xmx$XMX -Dimports.catalog=/d/imports/catalog.xml -cp '/cls:$LIB/*' PelletTsv '/d/$path'" >"$tsv.part" 2>"$tsv.err"
  rc=$?; dt=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ] && [ -s "$tsv.part" ]; then
    mv "$tsv.part" "$tsv"; rm -f "$tsv.err"; ok=$((ok+1))
  else
    docker kill "$NAME" >/dev/null 2>&1
    detail=$(grep -v '^\s*at ' "$tsv.err" | grep -iE 'exception|error|outofmemory' | head -1 | tr '\t' ' ')
    if [ $rc -eq 124 ] || [ $rc -eq 137 -a $dt -ge "$TIMEOUT" ]; then st=timeout; to=$((to+1))
    elif [ $rc -eq 137 ] || grep -q OutOfMemory "$tsv.err"; then st=memory-limit; mem=$((mem+1))
    else st=error; err=$((err+1)); fi
    printf '%s\t%s\t%s\t%s (rc=%s)\n' "$id" "$st" "$dt" "$detail" "$rc" >>"$FAIL"
    rm -f "$tsv.part" "$tsv.err"
  fi
  echo "$id rc=$rc ${dt}s" >&2
done <<<"$ids"
{
  echo "date: $(date -Is)"; echo "this run: ok=$ok timeout=$to error=$err memory-limit=$mem skipped=$skip"
  echo "wall-clock: $(( $(date +%s) - START )) s"; [ -n "$stopped" ] && echo "STOPPED: $stopped"
  echo "totals: tsv=$(find "$OUT/corpus" -name '*.tsv' | wc -l) failures_listed=$(wc -l <"$FAIL")"
} | tee "$SUMMARY"
