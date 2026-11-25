#!/bin/bash
# Usage: gold-standard/abox_crosscheck.sh DIR
# Compares Pellet's individual queries (AboxTsv.java: direct types, direct instances, same and
# different individuals, object property values) with `pellet-rs individuals --tsv` on every
# DIR/*.ofn (TASK-72); see classify_crosscheck.sh, which this runs, for the output and the limits.
# The full types are in the classification TSV: `classify_crosscheck.sh DIR` compares them.
HERE=$(cd "$(dirname "$0")" && pwd)
TSV_CLASS=AboxTsv RUST_COMMAND="individuals --tsv" exec "$HERE/classify_crosscheck.sh" "$@"
