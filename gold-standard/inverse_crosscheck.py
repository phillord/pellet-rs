#!/usr/bin/env python3
"""Cross-check of pellet-rs with and without the inverse axioms no constraint observes (TASK-301).

usage: inverse_crosscheck.py PELLET_RS DIR
For each DIR/*.ofn runs `classify`, `properties` and `individuals --tsv`, each as it is and with
PELLET_KEEP_INVERSES set, and prints DIFF for each pair whose output or exit code differs. A run
that does not answer in 10 s is counted, not compared. Also counts the files an axiom was left out
of. The whole check should run under a memory cap:
timeout 3000 systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 python3 -I ...
"""
import glob
import os
import subprocess
import sys

binary, directory = os.path.abspath(sys.argv[1]), sys.argv[2]
files = sorted(glob.glob(os.path.join(directory, "*.ofn")))


def run(command, path, extra):
    env = {k: v for k, v in os.environ.items() if k not in ("PELLET_KEEP_INVERSES", "PELLET_PROF")}
    env.update(extra)
    try:
        done = subprocess.run([binary] + command + [path], env=env, capture_output=True, timeout=10)
    except subprocess.TimeoutExpired:
        return None
    return done


compared = skipped = differ = left_out = 0
for path in files:
    prof = run(["classify"], path, {"PELLET_PROF": "1"})
    if prof is not None:
        lines = [l for l in prof.stderr.decode().splitlines() if l.startswith("roles grown by")]
        left_out += any(not l.endswith(" 0") for l in lines)
    for command in (["classify"], ["properties"], ["individuals", "--tsv"]):
        keep = run(command, path, {"PELLET_KEEP_INVERSES": "1"})
        drop = run(command, path, {})
        if keep is None or drop is None:
            skipped += 1
            if keep is not None:
                print("SLOWER (no answer without the axioms)", command[0], path)
            continue
        compared += 1
        if (keep.returncode, keep.stdout) != (drop.returncode, drop.stdout):
            differ += 1
            print("DIFF", command[0], path)
print("%d files (%d with an axiom left out): %d comparisons, %d differ, %d skipped"
      % (len(files), left_out, compared, differ, skipped))
