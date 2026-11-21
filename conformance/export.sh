#!/bin/sh
# Export the DIRECT-semantics W3C tests as files (data/export/<id>/{premise,conclusion}.{ofn,owl} + manifest.tsv)
# for the reasoners driven from the command line (rustdl, whelk-rs). Needs fetch.sh and the Pellet build.
set -e
C=$(cd "$(dirname "$0")" && pwd)
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
PLIB=/pj/src/cli/target/pelletcli/lib
TESTJAR=/pj/src/owlapi/target/pellet-owlapi-2.4.0-SNAPSHOT-tests.jar
ONTS=/pj/src/owlapi/src/test/resources/test_data/owlwg/ontologies
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$PJ":/pj -v "$C":/c -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
  mkdir -p /tmp/cls && javac -nowarn -cp '$PLIB/*:$TESTJAR' -d /tmp/cls /c/java/WgRun.java /c/java/WgExport.java &&
  java -cp '/tmp/cls:$TESTJAR:$PLIB/*' WgExport $ONTS/test-ontology.owl $ONTS/results-ontology.owl /c/data/w3c/all.rdf /c/data/export" > "$C/data/export.log" 2>&1
