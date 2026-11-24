#!/bin/sh
# Usage: gold-standard/run.sh ONTOLOGY_FILE   (path under the current directory or absolute)
# Prints Pellet's normalised TSV (see PelletTsv.java) on stdout.
# Imports resolve only from the local closure (corpus/data/imports/catalog.xml, made by corpus/fetch_imports.py;
# override with IMPORTS_DIR); the container has no network.
# Needs the build from docs/gold-standard.md in $PELLET_JAVA (default ~/src/rust/reasoners/pellet-java).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
ONT=$(readlink -f "$1")
IMPORTS=$(readlink -f "${IMPORTS_DIR:-$HERE/../corpus/data/imports}")
pj_docker 0 "
    mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls PelletTsv) &&
    java -Dimports.catalog=/imports/catalog.xml -cp '/tmp/cls:$LIB/*' PelletTsv /o/$(basename "$ONT")" \
  -v "$IMPORTS":/imports:ro -v "$HERE":/h -v "$(dirname "$ONT")":/o
