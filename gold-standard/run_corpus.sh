#!/bin/bash
# Usage: gold-standard/run_corpus.sh [ID_PREFIX]
# Runs the Pellet gold standard over every `kind = "gold-standard"` manifest entry lacking a TSV, writing
# corpus/data/gold-standard/<id>.tsv (the path the conformance runner reads). Resumable (skips existing
# TSVs), strictly serial, one capped JVM at a time (java -Xmx$XMX inside docker --memory=6g, no swap).
# Failures go to corpus/data/gold-standard/failures.tsv (id, status, seconds, detail); no TSV is left for
# them. Entries already listed there are retried only if FORCE_RETRY=1. Summary: gold-standard/summary.txt.
# Imports resolve only from corpus/data/imports/catalog.xml (corpus/fetch_imports.py); no network.
# Env: TIMEOUT (default 300 s), MEM (docker cap, default 6g), XMX (default 4g), MIN_AVAIL_MB (default 6144),
# PELLET_JAVA, MANIFEST (default corpus/manifest.json; bench/manifest.json for the benchmark set).
# A successful run also writes <id>.time: PelletTsv's "timing" line (load, consistency, classify, total ms
# inside the JVM) plus the docker wall seconds, as five tab-separated numbers.
# With FORCE_RETRY=1 a retried id's old failures.tsv line is replaced.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
CORPUS=$HERE/../corpus
TIMEOUT=${TIMEOUT:-300}
MIN_AVAIL_MB=${MIN_AVAIL_MB:-6144}
OUT=$CORPUS/data/gold-standard
DATA=$(readlink -f "$CORPUS/data")
CLS=$OUT/.cls
FAIL=$OUT/failures.tsv
SUMMARY=$OUT/summary.txt
mkdir -p "$OUT/corpus" "$CLS"; touch "$FAIL"


pj_compile PelletTsv || { echo "compile failed" >&2; exit 1; }

ids=$(python3 - "${MANIFEST:-$CORPUS/manifest.json}" "${1:-}" <<'P'
import json,sys
for e in json.load(open(sys.argv[1]))['entries']:
    if e.get('expected',{}).get('kind')=='gold-standard' and e['root']=='data' and e['id'].startswith(sys.argv[2]):
        print(e['id'], e['path'])
P
)
START=$(date +%s); ok=0; to=0; err=0; mem=0; skip=0; stopped=""
while read -r id path; do
  [ -z "$id" ] && continue
  tsv=$OUT/$id.tsv
  if [ -s "$tsv" ]; then skip=$((skip+1)); continue; fi
  if [ "${FORCE_RETRY:-0}" != 1 ] && cut -f1 "$FAIL" | grep -qxF "$id"; then skip=$((skip+1)); continue; fi
  a=$(avail_mb)
  if [ "$a" -lt "$MIN_AVAIL_MB" ]; then stopped="available ${a} MB < $MIN_AVAIL_MB before $id"; break; fi
  NAME=pellet-gold-standard-run
  if [ "${FORCE_RETRY:-0}" = 1 ]; then grep -vP "^\Q$id\E\t" "$FAIL" >"$FAIL.new"; mv "$FAIL.new" "$FAIL"; fi
  t0=$(date +%s)
  mkdir -p "$(dirname "$tsv")"
  pj_run_class "$NAME" "$TIMEOUT" PelletTsv "$path" "$tsv"
  rc=$?; dt=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ] && [ -s "$tsv.part" ]; then
    mv "$tsv.part" "$tsv"; ok=$((ok+1))
    { grep '^timing' "$tsv.err" | cut -f2-; echo "$dt"; } | paste -sd'\t' >"${tsv%.tsv}.time"; rm -f "$tsv.err"
  else
    if [ $rc -eq 124 ] || [ $rc -eq 137 -a $dt -ge "$TIMEOUT" ]; then st=timeout; to=$((to+1))
    elif [ $rc -eq 137 ] || grep -q OutOfMemory "$tsv.err"; then st=memory-limit; mem=$((mem+1))
    else st=error; err=$((err+1)); fi
    record_failure "$NAME" "$FAIL" "$id" "$st" "$dt" "$rc" "$(fail_detail "$tsv.err") [last phase: $(grep '^phase' "$tsv.err" | tail -1 | tr '\t' ' ')]"
    rm -f "$tsv.part" "$tsv.err"
  fi
  echo "$id rc=$rc ${dt}s" >&2
done <<<"$ids"
{
  echo "date: $(date -Is)"; echo "this run: ok=$ok timeout=$to error=$err memory-limit=$mem skipped=$skip"
  echo "wall-clock: $(( $(date +%s) - START )) s"; [ -n "$stopped" ] && echo "STOPPED: $stopped"
  echo "totals: tsv=$(find "$OUT/corpus" -name '*.tsv' | wc -l) failures_listed=$(wc -l <"$FAIL")"
} | tee "$SUMMARY"
