#!/bin/bash
# Usage: gold-standard/refused_premises.sh [convert|diff|all] (default all)
# TASK-212: the OWL 2 WG premises (manifest `wg/` entries) that pellet-rs refuses because horned-owl's RDF
# reader leaves triples unmapped (`pellet-rs classify` exits 2 with "incomplete RDF parse"), kept checked
# against Pellet. Pellet loads them with its own OWL API, so:
#   convert  one docker container runs ToFunctional.java (Pellet's OWL API) on each refused premise, writing
#            corpus/data/gold-standard/refused/<name>.ofn (what Pellet sees of the RDF file);
#   diff     classify_crosscheck.sh on those files: Pellet (one JVM, docker) against `pellet-rs classify --format tsv`,
#            consistency, unsatisfiable classes, subsumptions and types. Prints "N ontologies" then the diff, empty
#            when they agree; a file pellet-rs declines (not EL) shows as `unsupported`.
# The refused list is recomputed from the binary, so it shrinks if horned-owl's reader improves. A premise whose imports are not
# local (WebOnt-imports-013) fails to convert and is reported; the diff is not part of `cargo test`. Env: TIMEOUT (conversion, per ontology, default 60), PELLET_JAVA.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
CORPUS=$HERE/../corpus
DATA=$(corpus_data_dir)
OUT=$DATA/gold-standard/refused
TIMEOUT=${TIMEOUT:-60}
mkdir -p "$OUT"
step=${1:-all}

refused_list() {   # "name<TAB>path" for each wg premise the binary refuses as an incomplete RDF parse
  local bin=${PELLET_RS:-$HERE/../target/release/pellet-rs}
  python3 -I - "$CORPUS/manifest.json" <<'P' | while IFS=$'\t' read -r name path; do
import json, sys
for e in json.load(open(sys.argv[1]))['entries']:
    if e['id'].startswith('wg/') and e['root'] == 'data' and e['format'] == 'rdf_xml':
        print(e['id'][3:] + '\t' + e['path'])
P
    timeout 60 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$bin" classify "$DATA/$path" 2>&1 >/dev/null |
      grep -q "incomplete RDF parse" && printf '%s\t%s\n' "$name" "$path"
  done
}

if [ "$step" = convert ] || [ "$step" = all ]; then
  list=$(refused_list)
  [ -z "$list" ] && { echo "no refused premises"; exit 0; }
  printf '%s\n' "$list" >"$OUT/.todo"
  echo "converting $(wc -l <"$OUT/.todo") refused premises" >&2
  pj_docker 0 "
    mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls ToFunctional) || exit 1
    while IFS=\$(printf '\t') read -r name path; do
      timeout -k 5 $TIMEOUT java -Xmx1g -cp '/tmp/cls:$LIB/*' ToFunctional \"/d/\$path\" \"/o/\$name.ofn\" 2>/tmp/err ||
        { echo \"convert failed: \$name\" >&2; grep -iE 'exception|error' /tmp/err | head -1 >&2; }
    done </o/.todo" \
    --name pellet-refused-convert -v "$HERE":/h -v "$DATA":/d:ro -v "$OUT":/o
fi

if [ "$step" = diff ] || [ "$step" = all ]; then
  exec "$HERE/classify_crosscheck.sh" "$OUT"
fi
