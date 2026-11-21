#!/bin/sh
# Run the W3C OWL 2 test cases against FaCT++ (or JFact) through its OWL API 4.3.1 binding, on host JDK 11.
# Usage: conformance/run_factpp.sh factpp|jfact [TIMEOUT_MS] [ID_SUBSTRING]
# Output: data/results/REASONER.tsv, .log, .wall (like run_java.sh). Needs oracle/factpp/build.sh, fetch.sh,
# and the Pellet build of docs/oracle.md (only for its owlwg test-case parser; Pellet's OWL API 4.1.4 jar is left out).
set -e
R=${1:-factpp}; TMO=${2:-30000}; ONLY=$3
C=$(cd "$(dirname "$0")" && pwd)
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
FACT=${FACT_DIR:-$HOME/src/rust/reasoners/fact-plus-plus}
J11=${JAVA11_HOME:-/usr/lib/jvm/java-11-openjdk-amd64}
TESTJAR=$PJ/src/owlapi/target/pellet-owlapi-2.4.0-SNAPSHOT-tests.jar
ONTS=$PJ/src/owlapi/src/test/resources/test_data/owlwg/ontologies
PL=$(ls "$PJ"/src/cli/target/pelletcli/lib/*.jar | grep -v owlapi-distribution | tr '\n' ':')
CP="$(cat "$FACT/cp.txt"):$FACT/src/FaCT++.Java/target/factplusplus-1.7.0-SNAPSHOT.jar:$TESTJAR:$PL"
FAC=uk.ac.manchester.cs.factplusplus.owlapiv3.FaCTPlusPlusReasonerFactory
if [ "$R" = jfact ]; then CP="$CP:$FACT/jfact/jfact-4.0.4.jar"; FAC=uk.ac.manchester.cs.jfact.JFactFactory; fi
mkdir -p "$C/data/results" "$C/data/classes/$R"
OUT=$C/data/results/$R.tsv
START=$(date +%s)
"$J11/bin/javac" -nowarn -cp "$CP" -d "$C/data/classes/$R" "$C/java/WgRun.java" 2>"$C/data/results/$R.log"
# One JVM per test, run one at a time: FaCT++ is native code, so Thread.stop cannot reclaim a timed-out
# test and its memory grows (an all-in-one JVM reached 12 GB and was OOM-killed). Each JVM is capped
# (heap 1 GB, cgroup memory 3 GB, wall clock TMO + 30 s) and exits after its test.
IDS=$C/data/results/ids.txt
awk -F'\t' 'NR>1 && $4 ~ /DIRECT/ {print $1}' "$C/results/pellet.tsv" | sort > "$IDS"
echo "id	kind	status	semantics	profiles	reasoner	result	ms	detail" > "$OUT"
grep -F -- "$ONLY" "$IDS" | while IFS= read -r id; do
  T=$(mktemp)
  [ "$(free -m | awk '/^Mem/{print $7}')" -gt 4000 ] || { echo "low memory, stopping" >&2; exit 1; }
  S0=$(date +%s)
  # MemoryMax is a cgroup cap on the whole JVM, native FaCT++ included (-Xmx only caps the Java heap).
  systemd-run --user --scope -q -p MemoryMax=3G -p MemorySwapMax=0 \
    timeout -k 2 $(( TMO / 1000 + 30 )) "$J11/bin/java" -Xmx1g -XX:+UseSerialGC -Djava.library.path="$FACT/build/FaCT++.JNI" \
      -cp "$C/data/classes/$R:$CP" WgRun $R $FAC $ONTS/test-ontology.owl $ONTS/results-ontology.owl \
      $C/data/w3c/all.rdf "$T" $TMO "$id" >> "$C/data/results/$R.log" 2>&1 || RC=$?
  RC=${RC:-0}
  # the id filter is a substring match: keep only the exact row; a killed JVM is an ERROR row.
  row=$(awk -F'\t' -v id="$id" '$1==id' "$T")
  if [ -n "$row" ]; then echo "$row" >> "$OUT"
  else
    # No row and a quick death (well inside the wall-clock cap) is taken to be the cgroup OOM killer;
    # the exit status is not reliable under systemd-run. Checked by hand against the journal (oom-kill).
    RES=ERROR; [ $(( $(date +%s) - S0 )) -lt $(( TMO / 1000 + 25 )) ] && RES=MEMORY_LIMIT
    awk -F'\t' -v id="$id" -v r="$R" -v res="$RES" -v rc="$RC" '$1==id {print $1"\t"$2"\t"$3"\t"$4"\t"$5"\t"r"\t"res"\t0\tJVM killed or crashed (exit "rc")"}' "$C/results/pellet.tsv" >> "$OUT"
  fi
  unset RC
  rm -f "$T"
done
echo $(( $(date +%s) - START )) > "$C/data/results/$R.wall"
