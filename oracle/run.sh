#!/bin/sh
# Usage: oracle/run.sh ONTOLOGY_FILE   (path under the current directory or absolute)
# Prints Pellet's normalised TSV (see PelletTsv.java) on stdout.
# Needs the build from docs/oracle.md in $PELLET_JAVA (default ~/src/rust/reasoners/pellet-java).
set -e
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
HERE=$(cd "$(dirname "$0")" && pwd)
ONT=$(readlink -f "$1")
LIB=/pj/src/cli/target/pelletcli/lib
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PJ":/pj -v "$HERE":/h -v "$(dirname "$ONT")":/o -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
    mkdir -p /tmp/cls && javac -nowarn -cp '$LIB/*' -d /tmp/cls /h/PelletTsv.java &&
    java -cp '/tmp/cls:$LIB/*' PelletTsv /o/$(basename "$ONT")"
