#!/bin/bash
# Usage: gold-standard/properties_crosscheck.sh DIR
# Compares Pellet's property hierarchies, inverses, domains and ranges (PropertyTsv.java) with
# `pellet-rs properties` on every DIR/*.ofn (TASK-27); see classify_crosscheck.sh, which this
# runs, for the output and the limits.
HERE=$(cd "$(dirname "$0")" && pwd)
TSV_CLASS=PropertyTsv RUST_COMMAND=properties exec "$HERE/classify_crosscheck.sh" "$@"
