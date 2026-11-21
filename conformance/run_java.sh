#!/bin/sh
# Run the W3C OWL 2 test cases against a Java reasoner (pellet | hermit | elk).
# Usage: conformance/run_java.sh REASONER [TIMEOUT_MS] [ID_SUBSTRING]
# Output: data/results/REASONER.tsv (one row per test), data/results/REASONER.log, data/results/REASONER.wall (seconds)
# Needs: Docker image maven:3.6-jdk-8, the Pellet build of docs/oracle.md, and `fetch.sh` run once.
set -e
R=$1; TMO=${2:-30000}; ONLY=$3
C=$(cd "$(dirname "$0")" && pwd)
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
PLIB=/pj/src/cli/target/pelletcli/lib
TESTJAR=/pj/src/owlapi/target/pellet-owlapi-2.4.0-SNAPSHOT-tests.jar
ONTS=/pj/src/owlapi/src/test/resources/test_data/owlwg/ontologies
case $R in
  pellet) CP="$PLIB/*"; FAC=com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory ;;
  hermit) CP="/c/data/jars/hermit/*"; FAC=org.semanticweb.HermiT.ReasonerFactory ;;
  elk)    CP="/c/data/jars/elk/*"; FAC=org.semanticweb.elk.owlapi.ElkReasonerFactory ;;
  *) echo "unknown reasoner $R" >&2; exit 2 ;;
esac
mkdir -p "$C/data/results" "$C/data/classes"
OUT=/c/data/results/$R.tsv
START=$(date +%s)
# Hard cap: 20 minutes for the whole run, whatever the per-test limit does.
timeout 1200 docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -m 8g \
  -v "$PJ":/pj -v "$C":/c -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
    mkdir -p /tmp/cls && javac -nowarn -cp '$PLIB/*:$TESTJAR' -d /tmp/cls /c/java/WgRun.java &&
    java -Xmx4g -cp '/tmp/cls:$TESTJAR:$CP' WgRun $R $FAC $ONTS/test-ontology.owl $ONTS/results-ontology.owl /c/data/w3c/all.rdf $OUT $TMO $ONLY" \
  > "$C/data/results/$R.log" 2>&1 || echo "run ended abnormally ($?), see data/results/$R.log" >&2
echo $(( $(date +%s) - START )) > "$C/data/results/$R.wall"
