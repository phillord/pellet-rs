#!/bin/bash
# Usage: oracle/run_repros.sh   -- Pellet's profile verdicts (PelletProfile) for oracle/profile-repros/*.ofn,
# one line each: name TAB isEL TAB expressivity TAB owlapi EL QL RL DL. Needs the class built by run_profiles.sh.
HERE=$(cd "$(dirname "$0")" && pwd)
PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
CLS=$(readlink -f "$HERE/../corpus/data/oracle/.cls")
LIB=/pj/src/cli/target/pelletcli/lib
docker run --rm --network none --memory=6g --memory-swap=6g -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PJ":/pj -v "$HERE/profile-repros":/r:ro -v "$CLS":/cls -w /tmp --entrypoint sh maven:3.6-jdk-8 -c "
  for f in /r/*.ofn; do printf '%s\t' \$(basename \$f .ofn); java -Xmx2g -cp '/cls:$LIB/*' PelletProfile \$f 2>/dev/null; done"
