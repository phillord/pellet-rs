#!/bin/bash
# Usage: gold-standard/time_pellet.sh ID [ID...]
# Times Java Pellet (PelletTsv in the docker container of lib.sh, capped by MEM and TIMEOUT) on manifest
# ids such as bench/GO, one at a time, and prints one TSV line per id on stdout:
#   id  status  load_ms  consistency_ms  classify_ms  total_ms  docker_wall_s
# status is ok, timeout, memory-limit or error (the times are "-" then). Unlike run_corpus.sh it keeps
# no TSV and records nothing in failures.tsv: it is for timing (bench/night.py, TASK-201), so the
# comparison column exists for ontologies that have no gold standard (GO, EFO, GALEN, NCIT).
# Env: TIMEOUT (default 900 s), MEM, XMX, JAVA_OPTS, PELLET_JAVA (see lib.sh). Needs docker.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
ROOT=$HERE/..
TIMEOUT=${TIMEOUT:-900}
JAVA_OPTS=${JAVA_OPTS:--Xss512m}  # Pellet overflows the default stack on GALEN
export JAVA_OPTS
DATA=$(readlink -f "$ROOT/corpus/data")
CLS=$DATA/gold-standard/.cls
SCRATCH=$DATA/gold-standard/.timing
mkdir -p "$CLS" "$SCRATCH"
[ $# -gt 0 ] || { sed -n 2,3p "$0" >&2; exit 2; }

pj_compile PelletTsv >&2 || { echo "compile failed" >&2; exit 1; }
for id in "$@"; do
  path=$(python3 - "$ROOT" "$id" <<'P'
import json, sys
for m in ("corpus/manifest.json", "bench/manifest.json"):
    for e in json.load(open(f"{sys.argv[1]}/{m}"))["entries"]:
        if e["id"] == sys.argv[2]:
            print(e["path"])
P
)
  [ -n "$path" ] || { printf '%s\terror\t-\t-\t-\t-\t-\n' "$id"; echo "no manifest entry $id" >&2; continue; }
  tmp=$SCRATCH/$(echo "$id" | tr / _)
  t0=$(date +%s)
  pj_run_class pellet-time-run "$TIMEOUT" PelletTsv "$path" "$tmp"
  rc=$?; dt=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ] && grep -q '^timing' "$tmp.err"; then
    printf '%s\tok\t%s\t%s\n' "$id" "$(grep '^timing' "$tmp.err" | cut -f2-)" "$dt"
  else
    if [ $rc -eq 124 ] || [ $rc -eq 137 -a $dt -ge "$TIMEOUT" ]; then st=timeout
    elif [ $rc -eq 137 ] || grep -q OutOfMemory "$tmp.err"; then st=memory-limit
    else st=error; fi
    docker kill pellet-time-run >/dev/null 2>&1
    printf '%s\t%s\t-\t-\t-\t-\t%s\n' "$id" "$st" "$dt"
    echo "$id: $st rc=$rc $(fail_detail "$tmp.err")" >&2
  fi
  rm -f "$tmp.part" "$tmp.err"  # the classification output of a big ontology is large
done
