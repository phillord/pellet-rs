#!/bin/sh
# Usage: gold-standard/factpp/run.sh ONTOLOGY_FILE   (env TIMEOUT=seconds, default 300; REASONER=factpp|jfact)
# Prints FaCT++'s normalised TSV (same format as gold-standard/run.sh) on stdout, one JVM per ontology.
# Exit: 0 ok, 124 timeout, else error (message on stderr). Needs gold-standard/factpp/build.sh first.
. "$(dirname "$0")/../lib.sh"
R=${REASONER:-factpp}
ONT=$(readlink -f "$1")
CP="$FACT/harness:$FACT/src/FaCT++.Java/target/factplusplus-1.7.0-SNAPSHOT.jar:$(cat "$FACT/cp.txt")"
[ "$R" = jfact ] && CP="$CP:$FACT/jfact/*"
exec timeout -k 5 "${TIMEOUT:-300}" "$J11/bin/java" -Dreasoner="$R" \
  -Djava.library.path="$FACT/build/FaCT++.JNI" -cp "$CP" FactTsv "$ONT"
