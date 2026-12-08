#!/usr/bin/env python3
"""Cross-check of pellet-rs with and without an optimisation, which must change no answer.

usage: option_crosscheck.py CHECK DIR [BINARY]
For each DIR/*.ofn runs CHECK's commands twice, with the optimisation off (the reference) and on:
  cd       `classify` and `realize`, off with --no-cd (TASK-344), e.g. on the files of
           `random_alc.py DIR COUNT SEED AXIOMS cdloop`;
  inverse  `classify`, `properties` and `individuals --tsv`, off with PELLET_KEEP_INVERSES set
           (TASK-301), e.g. on the files of random_inverse.py. Also counts the files an axiom was
           left out of.
BINARY defaults to the release build. A pair whose exit code or output differs is printed as DIFF.
A pair not compared is counted as unanswered (either run over the time limit, or both declined) or
as failed (either run ending with any other code than an answer's, printed as FAILED); SLOWER marks
one the reference alone answered. Exits 1 on any difference or failure, or if nothing was compared,
and 2 if BINARY cannot be run. The whole check is in one memory capped scope.
"""
import glob
import os
import subprocess
import sys

ANSWERS = (0, 3, 6)  # answered, inconsistent, declined: docs/exit-codes.md
STOPPED, DECLINED = 4, 6
# name: (commands, reference's extra arguments, reference's environment, seconds per run)
CHECKS = {
    "cd": ((["classify"], ["realize"]), ["--no-cd"], {}, 20),
    "inverse": ((["classify"], ["properties"], ["individuals", "--tsv"]), [],
                {"PELLET_KEEP_INVERSES": "1"}, 10),
}

if len(sys.argv) not in (3, 4) or sys.argv[1] not in CHECKS:
    sys.exit(__doc__)
if not os.environ.get("CROSSCHECK_CAPPED"):
    os.execvpe("systemd-run", ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G",
                               "-p", "MemorySwapMax=0", sys.executable, "-I", os.path.abspath(__file__)]
               + sys.argv[1:], {**os.environ, "CROSSCHECK_CAPPED": "1"})

check, directory = sys.argv[1], sys.argv[2]
commands, reference_args, reference_env, seconds = CHECKS[check]
here = os.path.dirname(os.path.abspath(__file__))
binary = os.path.abspath(sys.argv[3] if len(sys.argv) == 4 else os.path.join(here, "../target/release/pellet-rs"))
if not (os.path.isfile(binary) and os.access(binary, os.X_OK)):
    print("not an executable:", binary, file=sys.stderr)
    sys.exit(2)


def run(args, extra_env):
    """The finished process, or None if it did not answer in time."""
    env = {k: v for k, v in os.environ.items() if k not in ("PELLET_KEEP_INVERSES", "PELLET_PROF")}
    env.update(extra_env)
    try:
        done = subprocess.run([binary] + args, env=env, capture_output=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        return None
    return None if done.returncode == STOPPED else done


def left_an_axiom_out(path):
    prof = run(["classify", path], {"PELLET_PROF": "1"})
    return prof is not None and any(l.startswith("roles grown by") and not l.endswith(" 0")
                                    for l in prof.stderr.decode(errors="replace").splitlines())


files = sorted(glob.glob(os.path.join(directory, "*.ofn")))
same = differ = unanswered = failed = left_out = 0
for path in files:
    if check == "inverse":
        left_out += left_an_axiom_out(path)
    for command in commands:
        reference = run(command + reference_args + [path], reference_env)
        optimised = run(command + [path], {})
        codes = [None if r is None else r.returncode for r in (reference, optimised)]
        if any(c is not None and c not in ANSWERS for c in codes):
            failed += 1
            print("FAILED", command[0], path, "exit codes (off, on):", *codes)
        elif None in codes or codes == [DECLINED, DECLINED]:
            unanswered += 1
            if codes[0] not in (None, DECLINED) and codes[1] is None:
                print("SLOWER (no answer with the optimisation)", command[0], path)
        elif (codes[0], reference.stdout) == (codes[1], optimised.stdout):
            same += 1
        else:
            differ += 1
            print("DIFF", command[0], path)
note = " (%d with an axiom left out)" % left_out if check == "inverse" else ""
print("%d files%s: same %d differ %d unanswered %d failed %d"
      % (len(files), note, same, differ, unanswered, failed))
sys.exit(1 if differ or failed or not same + differ else 0)
