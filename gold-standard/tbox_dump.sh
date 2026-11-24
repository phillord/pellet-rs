#!/bin/sh
# Usage: gold-standard/tbox_dump.sh ONTOLOGY_FILE
# Prints Pellet's prepared TBox (Tu: name -> unfoldings; Tg: UC) after absorption. Diagnostic only; same
# loading and docker limits as run.sh. Used to check src/tbox against Pellet.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
ONT=$(readlink -f "$1")
IMPORTS=$(readlink -f "${IMPORTS_DIR:-$HERE/../corpus/data/imports}")
pj_docker 0 "
    mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls TBoxDump) &&
    java -Xmx4g -Dimports.catalog=/imports/catalog.xml -cp '/tmp/cls:$LIB/*' TBoxDump /o/$(basename "$ONT")" \
  -v "$IMPORTS":/imports:ro -v "$HERE":/h -v "$(dirname "$ONT")":/o
