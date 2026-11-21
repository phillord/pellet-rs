#!/bin/sh
# Build FaCT++ (native JNI + OWL API 4 wrapper) and the TSV harness. See docs/factpp.md.
# Everything goes under $FACT_DIR (default ~/src/rust/reasoners/fact-plus-plus), outside git.
set -e
FACT=${FACT_DIR:-$HOME/src/rust/reasoners/fact-plus-plus}
HERE=$(cd "$(dirname "$0")" && pwd)
PIN=650a50ce78a2f9c7fd609a2ee82b72b6e25f34ee   # master, 2017-12-05 (post Release-1.6.5)
mkdir -p "$FACT"
[ -d "$FACT/src/.git" ] || git clone https://bitbucket.org/dtsarkov/factplusplus "$FACT/src"
git -C "$FACT/src" checkout -q "$PIN" 2>/dev/null || { git -C "$FACT/src" fetch -q origin "$PIN" && git -C "$FACT/src" checkout -q "$PIN"; }
# Native kernel + JNI library. Two flags are needed for a modern toolchain, no source edits.
cmake -S "$FACT/src" -B "$FACT/build" -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_POLICY_VERSION_MINIMUM=3.5 -DCMAKE_CXX_FLAGS="-include cstdint -w"
cmake --build "$FACT/build" -j"$(nproc)"
# Java wrapper (needs JDK 8 + Maven 3.6; use the same docker image as the Pellet oracle).
# Maven runs as the current user; its repository is $FACT/m2.
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$FACT":/w -w /w/src/FaCT++.Java maven:3.6-jdk-8 sh -c \
  "mvn -q -Dmaven.repo.local=/w/m2 -DskipTests package &&
   mvn -q -Dmaven.repo.local=/w/m2 dependency:build-classpath -Dmdep.outputFile=/w/cp.txt"
sed -i "s|/w/|$FACT/|g" "$FACT/cp.txt"
# Harness: compile with host JDK 11 (the wrapper's OWL API 4.3.1 does not run on JDK 17+).
J11=${JAVA11_HOME:-/usr/lib/jvm/java-11-openjdk-amd64}
mkdir -p "$FACT/harness"
"$J11/bin/javac" -nowarn -cp "$(cat "$FACT/cp.txt")" -d "$FACT/harness" "$HERE/FactTsv.java"
# JFact (pure Java, OWL API 4 build), optional second cross-check.
mkdir -p "$FACT/jfact"
[ -f "$FACT/jfact/jfact-4.0.4.jar" ] || curl -sfo "$FACT/jfact/jfact-4.0.4.jar" \
  https://repo1.maven.org/maven2/net/sourceforge/owlapi/jfact/4.0.4/jfact-4.0.4.jar
echo "built: $FACT"
