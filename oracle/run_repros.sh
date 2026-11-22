#!/bin/bash
# Usage: oracle/run_repros.sh   -- Pellet's profile verdicts (PelletProfile) for oracle/profile-repros/*.ofn,
# one line each: name TAB isEL TAB expressivity TAB owlapi EL QL RL DL. Needs the class built by run_profiles.sh.
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
CLS=$(readlink -f "$HERE/../corpus/data/oracle/.cls")
pj_docker 0 "
  for f in /r/*.ofn; do printf '%s\t' \$(basename \$f .ofn); java -Xmx2g -cp '/cls:$LIB/*' PelletProfile \$f 2>/dev/null; done" \
  -v "$HERE/profile-repros":/r:ro -v "$CLS":/cls
