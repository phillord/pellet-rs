#!/bin/sh
# Export the DIRECT-semantics W3C tests as files (data/export/<id>/{premise,conclusion}.{ofn,owl} + manifest.tsv)
# for the reasoners driven from the command line (rustdl, whelk-rs). Needs fetch.sh and the Pellet build.
set -e
C=$(cd "$(dirname "$0")" && pwd)
. "$C/../gold-standard/lib.sh"
TESTJAR=/pj/src/owlapi/target/pellet-owlapi-2.4.0-SNAPSHOT-tests.jar
ONTS=/pj/src/owlapi/src/test/resources/test_data/owlwg/ontologies
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$PJ":/pj -v "$C":/c -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
  mkdir -p /tmp/cls && javac -nowarn -cp '$PLIB/*:$TESTJAR' -d /tmp/cls /c/java/WgRun.java /c/java/WgExport.java &&
  java -cp '/tmp/cls:$TESTJAR:$PLIB/*' WgExport $ONTS/test-ontology.owl $ONTS/results-ontology.owl /c/data/w3c/all.rdf /c/data/export" > "$C/data/export.log" 2>&1
# The cases the OWL API cannot export (TASK-222): sources from all.rdf (export_failed.py), the merge of
# a premise and its imports by the OWL API (ToFunctional), then the manifest rows (export_failed.py again).
python3 -I "$C/export_failed.py" "$C/data" > "$C/data/export_failed.log"
for d in "$C"/data/export/*/; do
  [ -e "$d/import0.owl" ] && [ ! -e "$d/premise.ofn" ] || continue
  n=$(basename "$d")
  docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$PJ":/pj -v "$C/../gold-standard":/h -v "$d":/d -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
    mkdir -p /tmp/cls && javac -nowarn -cp '$PLIB/*' -d /tmp/cls /h/ToFunctional.java &&
    java -cp '/tmp/cls:$PLIB/*' ToFunctional \$(ls /d/premise.owl /d/import*.owl) /d/premise.ofn" >> "$C/data/export.log" 2>&1 ||
    echo "ToFunctional failed for $n" >&2
done
python3 -I "$C/export_failed.py" "$C/data" >> "$C/data/export_failed.log"
