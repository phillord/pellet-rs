#!/bin/sh
# Fetch everything the conformance runs need into data/ (gitignored). Idempotent.
#  - data/w3c/all.rdf  : W3C OWL 2 test case export (non-rejected, all semantics/species).
#      Copied from hermit-rs/tests/owl_wg/all.rdf (an owl.semanticweb.org wiki export;
#      the live exports/ URL is gone). Override with W3C_ALL_RDF.
#  - data/jars/hermit  : HermiT 1.4.3.456 + OWL API 4.5.6 (Maven Central, via docker maven)
#  - data/jars/elk     : ELK 0.6.0 (GitHub release) on top of the same OWL API 4.5.6
# Pellet itself comes from the build in docs/gold-standard.md.
set -e
C=$(cd "$(dirname "$0")" && pwd)
HR=${HERMIT_RS:-$HOME/src/rust/reasoners/hermit-rs}
mkdir -p "$C/data/w3c" "$C/data/jars"
[ -f "$C/data/w3c/all.rdf" ] || cp "${W3C_ALL_RDF:-$HR/tests/owl_wg/all.rdf}" "$C/data/w3c/all.rdf"
if [ ! -d "$C/data/jars/hermit" ]; then
  docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$C":/c -w /c/java/hermit maven:3.6-jdk-8 \
    mvn -B -q -Dmaven.repo.local=/c/data/m2 dependency:copy-dependencies -DoutputDirectory=/c/data/jars/hermit
fi
if [ ! -d "$C/data/jars/elk" ]; then
  T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
  curl -sL -o "$T/elk.zip" https://github.com/liveontologies/elk-reasoner/releases/download/v0.6.0/elk-distribution-owlapi-0.6.0.zip
  unzip -q "$T/elk.zip" -d "$T/x"
  mkdir -p "$C/data/jars/elk"
  # ELK needs guava 33 and slf4j 2; the OWL API/HermiT set carries guava 18 and slf4j 1.7, so build a separate dir without it.
  cp "$C"/data/jars/hermit/*.jar "$C/data/jars/elk/"
  rm "$C"/data/jars/elk/guava-*.jar "$C"/data/jars/elk/slf4j-api-*.jar "$C"/data/jars/elk/jcl-over-slf4j-*.jar "$C"/data/jars/elk/org.semanticweb.hermit-*.jar
  cp "$T"/x/*/elk-owlapi-library-0.6.0.jar "$T"/x/*/lib/*.jar "$C/data/jars/elk/"
  rm -f "$C"/data/jars/elk/*-sources.jar
fi
