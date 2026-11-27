#!/bin/bash
# Usage: gold-standard/inconsistent_crosscheck.sh [DIR]   (default gold-standard/inconsistent-repros)
# TASK-194: what Pellet does when asked to classify, realise and answer individual and property queries of an
# inconsistent ontology. For each DIR/*.ofn writes DIR/<name>.owlapi (InconsistentTsv: every OWL API query with its
# result or exception) and DIR/<name>.cli (the `pellet` CLI commands classify, realize, consistency, unsatisfiable: exit
# code and first lines of output) from the Docker Pellet, one capped container. Compare with pellet-rs by hand (docs/gold-standard.md).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=$(readlink -f "${1:-$HERE/inconsistent-repros}")
pj_docker 600 "
  mkdir -p /tmp/cls && $(pj_javac_cmd /tmp/cls InconsistentTsv) || exit 1
  for f in /t/*.ofn; do
    n=\$(basename \$f .ofn)
    java -Xmx2g -cp '/tmp/cls:$LIB/*' InconsistentTsv \$f >/t/\$n.owlapi 2>/t/\$n.owlapi.err
    for c in consistency classify realize unsat explain; do
      rc=0; sh /pj/src/cli/target/pelletcli/bin/pellet \$c \$f >/tmp/o 2>/tmp/e || rc=\$?
      printf '%s\trc=%s\n' \$c \$rc
      grep -v '^[[:space:]]*at ' /tmp/o | head -5 | sed 's/^/  out: /'
      grep -v '^[[:space:]]*at ' /tmp/e | grep -v 'WARN\\|SLF4J\\|log4j' | head -5 | sed 's/^/  err: /'
    done >/t/\$n.cli
  done" -v "$HERE":/h -v "$DIR":/t
