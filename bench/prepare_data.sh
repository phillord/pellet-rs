#!/bin/bash
# Usage: bench/prepare_data.sh
# Builds corpus/data/bench-corpus/ (gitignored) for bench/manifest.json from the ontology-corpus checkout
# (~/src/rust/ontology-corpus; override with ONT_CORPUS), one EFO download, and ROBOT. Skips what exists.
#   GO.ofn      ontology-corpus bench/docs/GO.ofn (GO.gz, release 2026-06-15, converted to OFN)
#   GALEN.ofn   GALEN.gz through `robot convert` (horned-owl refuses the RDF/XML as incomplete; the OWL API
#               drops 59 dangling intersectionOf triples; both reasoners read the OFN)
#   EFO.ofn     EFO v3.96.0 (EBISPOT/efo release) through `robot convert`, as for GALEN
#   NCIT.owl    ThesaurusInferred.owl out of NCIT.gz (a zip; 926 MB; horned-owl reads it completely)
#   ofn/<name>.ofn  ROBOT conversions for hermit-rs, which reads only .ofn and .owx: NCIT and the EL
#               corpus ontologies that bench/run_bench.py --tool hermit-rs is asked about (FTC FYPO TCO TTO)
#   owl/<name>.owl  RDF/XML conversions for whelk-rs: GO GALEN EFO FTC TCO (bench/night.py makes missing ones)
set -eu
OC=${ONT_CORPUS:-$HOME/src/rust/ontology-corpus}
D=$(cd "$(dirname "$0")/../corpus/data" && pwd)/bench-corpus
export ROBOT_JAVA_ARGS=${ROBOT_JAVA_ARGS:--Xmx18g}
mkdir -p "$D/ofn" "$D/owl"
cd "$D"
[ -e GO.ofn ] || cp "$OC/bench/docs/GO.ofn" GO.ofn
if [ ! -e GALEN.ofn ]; then
  zcat "$OC/corpus/GALEN.gz" >GALEN.owl; robot convert --input GALEN.owl --format ofn --output GALEN.ofn; rm GALEN.owl
fi
if [ ! -e EFO.ofn ]; then
  curl -sL -o EFO.owl https://github.com/EBISPOT/efo/releases/latest/download/efo.owl  # releases move on: the tested one is v3.96.0
  robot convert --input EFO.owl --format ofn --output EFO.ofn; rm EFO.owl
fi
if [ ! -e NCIT.owl ]; then
  tmp=$(mktemp -d); zcat "$OC/corpus/NCIT.gz" >"$tmp/n.zip"; unzip -p "$tmp/n.zip" ThesaurusInferred.owl >NCIT.owl; rm -r "$tmp"
fi
[ -e ofn/NCIT.ofn ] || robot convert --input NCIT.owl --format ofn --output ofn/NCIT.ofn
for n in FTC FYPO TCO TTO; do
  [ -e "ofn/$n.ofn" ] || robot convert --input "$(ls "$D"/../ontology-corpus/$n.* | head -1)" --format ofn --output "ofn/$n.ofn"
done
for n in GO GALEN EFO; do
  [ -e "owl/$n.owl" ] || robot convert --input "$n.ofn" --format owl --output "owl/$n.owl"
done
for n in FTC TCO; do
  [ -e "owl/$n.owl" ] || robot convert --input "$(ls "$D"/../ontology-corpus/$n.* | head -1)" --format owl --output "owl/$n.owl"
done
