#!/bin/sh
# Usage: oracle/explain.sh ONTOLOGY_FILE
# Prints Pellet's consistency verdict and, if inconsistent, one minimal explanation (axioms). Same
# loading and docker limits as run.sh; diagnostic only, not part of the oracle output.
set -e
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
HERE=$(cd "$(dirname "$0")" && pwd)
ONT=$(readlink -f "$1")
IMPORTS=$(readlink -f "${IMPORTS_DIR:-$HERE/../corpus/data/imports}")
LIB=/pj/src/cli/target/pelletcli/lib
docker run --rm --network none --memory=6g --memory-swap=6g -v "$IMPORTS":/imports:ro -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PJ":/pj -v "$HERE":/h -v "$(dirname "$ONT")":/o -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
    mkdir -p /tmp/cls && javac -nowarn -cp '$LIB/*' -d /tmp/cls /h/LocalImports.java /h/Explain.java &&
    java -Xmx4g -Dimports.catalog=/imports/catalog.xml -cp '/tmp/cls:$LIB/*' Explain /o/$(basename "$ONT")"
