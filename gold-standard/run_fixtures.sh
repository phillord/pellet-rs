#!/bin/bash
# Usage: gold-standard/run_fixtures.sh
# Pellet gold standard TSVs for the small manifest entries run_corpus.sh does not cover: W3C OWL 2 WG
# premises and inputs (`wg/...`, root data) and whelk-rs inference fixtures (`whelk/...`, asserted file only).
# Writes corpus/data/gold-standard/<id>.tsv (resumable: existing TSVs are skipped). One docker container
# (--memory=6g, no swap, no network), one java (-Xmx2g, 60 s) at a time. Failures: corpus/data/gold-standard/fixture-failures.tsv.
# Env: TIMEOUT (per ontology, default 60), PELLET_JAVA, WHELK_RS_FIXTURES.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
CORPUS=$HERE/../corpus
TIMEOUT=${TIMEOUT:-60}
OUT=$CORPUS/data/gold-standard
DATA=$(readlink -f "$CORPUS/data")
ROOT=$HERE; while [ ! -d "$ROOT/whelk-rs" ] && [ "$ROOT" != / ]; do ROOT=$(dirname "$ROOT"); done   # worktrees are at varying depths
WHELK=$(readlink -f "${WHELK_RS_FIXTURES:-$ROOT/whelk-rs/master/src/data/inference-tests}")
FAIL=$OUT/fixture-failures.tsv
mkdir -p "$OUT/wg" "$OUT/whelk" "$OUT/.cls"; : >"$FAIL"
# "id<TAB>path inside the container" for entries that still lack a TSV
todo=$(python3 - "$CORPUS/manifest.json" "$OUT" <<'P'
import json, os, sys
m = json.load(open(sys.argv[1]))
for e in m['entries']:
    i = e['id']
    if i.startswith('wg/') and e['root'] == 'data' or i.startswith('whelk/') and e['path'].endswith('-asserted.owx'):
        tsv = sys.argv[2] + '/' + i + '.tsv'
        if not (os.path.exists(tsv) and os.path.getsize(tsv)):
            print(i + '\t' + ('/d/' if i.startswith('wg/') else '/w/') + e['path'])
P
)
[ -z "$todo" ] && { echo "nothing to do"; exit 0; }
printf '%s\n' "$todo" >"$OUT/.todo"
pj_docker 0 "
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls PelletTsv) || exit 1
  while IFS=\$(printf '\t') read -r id path; do
    if timeout -k 5 $TIMEOUT java -Xmx2g -Dimports.catalog=/d/imports/catalog.xml -cp '/tmp/cls:$LIB/*' PelletTsv \"\$path\" >\"/o/\$id.tsv.part\" 2>/tmp/err && [ -s \"/o/\$id.tsv.part\" ]; then
      mv \"/o/\$id.tsv.part\" \"/o/\$id.tsv\"
    else
      rm -f \"/o/\$id.tsv.part\"; printf '%s\t%s\n' \"\$id\" \"\$(grep -iE 'exception|error' /tmp/err | head -1 | tr '\t' ' ')\" >>/o/fixture-failures.tsv
    fi
  done </o/.todo" \
  --name pellet-gold-standard-fixtures -v "$HERE":/h -v "$DATA":/d:ro -v "$WHELK":/w:ro -v "$OUT":/o
rm -f "$OUT/.todo"
echo "TSVs: $(find "$OUT/wg" "$OUT/whelk" -name '*.tsv' | wc -l); failures: $(wc -l <"$FAIL") (see $FAIL)"
