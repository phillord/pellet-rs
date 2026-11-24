#!/bin/sh
# Usage: gold-standard/explain.sh ONTOLOGY_FILE
# Prints Pellet's consistency verdict and, if inconsistent, one minimal explanation (axioms). Same
# loading and docker limits as run.sh; diagnostic only, not part of the gold standard output.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
ONT=$(readlink -f "$1")
IMPORTS=$(readlink -f "${IMPORTS_DIR:-$HERE/../corpus/data/imports}")
pj_docker 0 "
    mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls Explain) &&
    java -Xmx4g -Dimports.catalog=/imports/catalog.xml -cp '/tmp/cls:$LIB/*' Explain /o/$(basename "$ONT")" \
  -v "$IMPORTS":/imports:ro -v "$HERE":/h -v "$(dirname "$ONT")":/o
