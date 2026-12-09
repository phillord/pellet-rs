#!/usr/bin/env python3
"""Cross-check of runs that must give the same answers: with and without an optimisation, two
builds, or the classifier against the pairwise tableau check.

usage: option_crosscheck.py CHECK DIR [BINARY...]
For each DIR/*.ofn runs CHECK's reference and compares the other runs with it:
  cd       `classify` and `realize`, against --no-cd (TASK-344), e.g. on the files of
           `random_alc.py DIR COUNT SEED AXIOMS cdloop`;
  inverse  `classify`, `properties` and `individuals --tsv`, against PELLET_KEEP_INVERSES
           (TASK-301), e.g. on the files of random_inverse.py. Counts the files an axiom was left
           out of;
  cache    sat_dump with the subsumptions, against SAT_DUMP_NO_CACHE (TASK-217), e.g. on the files
           of random_alc.py; set PELLET_LAZY_DOMAINS_MIN=1 to reach the lazy domains on small ones;
  lazy     sat_dump with the subsumptions and instances, with the lazy rules, with and without the
           caches, against the disjunctions (TASK-276), on the files of random_lazy.py. Counts the
           files with a lazy rule;
  old-new  the sat_dump of two builds, `old-new DIR OLD NEW` (TASK-188 and TASK-215). Build the old
           one in a throwaway worktree of the old commit and copy
           `target/release/examples/sat_dump` out. SAT_DUMP_* and PELLET_LAZY_DOMAINS_MIN are taken
           from the environment. Which build is right is then a question for Pellet
           (sat_crosscheck.sh, hermit_check.py); reduce_diff.py shrinks a file;
  tableau  `classify --format tsv`, with and without --no-cd, against examples/tableau_classify.rs
           (TASK-258), e.g. on the files of random_el.py or random_alc.py. An inconsistent
           ontology agrees if the tableau finds every class unsatisfiable.
BINARY... replaces the release builds, all of CHECK's or none: pellet-rs (cd, inverse), sat_dump
(cache, lazy), pellet-rs and tableau_classify (tableau). A comparison that disagrees is printed as
DIFF with the runs that differ from the reference. A comparison not made is counted as unanswered
(a run over the time limit, or all declined) or as failed (a run ending with any other code than an
answer's, printed as FAILED); SLOWER marks one the reference answered and another run did not, which
is a failure for lazy, old-new and tableau. Exits 1 on any difference or failure, or if nothing was
compared, and 2 if a BINARY cannot be run. The whole check is in one memory capped scope.
"""
import glob
import os
import re
import subprocess
import sys

ANSWERS = (0, 3, 6)  # answered, inconsistent, declined: docs/exit-codes.md
STOPPED, DECLINED = 4, 6
PELLET, SAT_DUMP, TABLEAU = "pellet-rs", "examples/sat_dump", "examples/tableau_classify"


def identical(reference, other, path):
    return (reference.returncode, reference.stdout) == (other.returncode, other.stdout)


def as_tableau(reference, other, path):
    """Whether `classify --format tsv` says what tableau_classify says."""
    expected = sorted(l for l in reference.stdout.splitlines() if not l.startswith(b"FILE\t"))
    got = other.stdout.splitlines()
    if b"consistent\tfalse" in got:
        with open(path, "rb") as ontology:
            classes = ontology.read().count(b"Declaration(Class")
        return sum(l.startswith(b"unsat\t") for l in expected) == classes
    # tableau_classify omits the consistency line and `sub C owl:Thing`
    thing = b"owl#Thing"
    return expected == sorted(
        l for l in got if not l.startswith(b"consistent\t")
        and not (l.startswith(b"sub\t") and l.endswith(thing) and not l.split(b"\t")[1].endswith(thing)))


# A run is (label, index into the check's programs, arguments after the command, environment); a
# program of None has to be given. `note` counts the files where a line of the first run's
# PELLET_PROF report matches. `slower` makes a SLOWER a failure.
def check(programs, reference, runs, seconds, commands=([],), agree=identical, note=None, slower=False):
    return dict(programs=programs, reference=reference, runs=runs, seconds=seconds,
                commands=commands, agree=agree, note=note, slower=slower)


SUBS = {"SAT_DUMP_SUBS": "1"}
BOTH = {**SUBS, "SAT_DUMP_TYPES": "1"}
LAZY = {**BOTH, "PELLET_LAZY_DOMAINS_MIN": "1"}
TSV = ["classify", "--format", "tsv"]
CHECKS = {
    "cd": check([PELLET], ("no-cd", 0, ["--no-cd"], {}), [("cd", 0, [], {})], 20,
                commands=(["classify"], ["realize"])),
    "inverse": check([PELLET], ("kept", 0, [], {"PELLET_KEEP_INVERSES": "1"}),
                     [("left-out", 0, [], {})], 10,
                     commands=(["classify"], ["properties"], ["individuals", "--tsv"]),
                     note=(r"^roles grown by.*(?<! 0)$", "with an axiom left out")),
    "cache": check([SAT_DUMP], ("no-cache", 0, [], {**SUBS, "SAT_DUMP_NO_CACHE": "1"}),
                   [("cache", 0, [], SUBS)], 10),
    "lazy": check([SAT_DUMP], ("eager", 0, [], {**BOTH, "PELLET_LAZY_DOMAINS_MIN": "1000000"}),
                  [("lazy", 0, [], LAZY), ("no-cache", 0, [], {**LAZY, "SAT_DUMP_NO_CACHE": "1"})], 10,
                  note=(r"unfoldings made lazy|[1-9][0-9]* lazy\)", "with lazy rules"), slower=True),
    "old-new": check([None, None], ("old", 0, [], {}), [("new", 1, [], {})], 10, slower=True),
    "tableau": check([PELLET, TABLEAU], ("tableau", 1, [], {}),
                     [("cd", 0, TSV, {}), ("no-cd", 0, TSV + ["--no-cd"], {})], 60,
                     agree=as_tableau, slower=True),
}

if len(sys.argv) < 3 or sys.argv[1] not in CHECKS:
    sys.exit(__doc__)
name, directory, given = sys.argv[1], sys.argv[2], sys.argv[3:]
spec = CHECKS[name]
if len(given) != len(spec["programs"]) and (given or None in spec["programs"]):
    sys.exit(__doc__)
if not os.environ.get("CROSSCHECK_CAPPED"):
    os.execvpe("systemd-run", ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G",
                               "-p", "MemorySwapMax=0", sys.executable, "-I", os.path.abspath(__file__)]
               + sys.argv[1:], {**os.environ, "CROSSCHECK_CAPPED": "1"})

release = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../target/release")
binaries = [os.path.abspath(b) for b in given or [os.path.join(release, p) for p in spec["programs"]]]
for binary in binaries:
    if not (os.path.isfile(binary) and os.access(binary, os.X_OK)):
        print("not an executable:", binary, file=sys.stderr)
        sys.exit(2)


def run(command, one, path, prof):
    """The finished process, or None if it did not answer in time."""
    _, program, args, extra_env = one
    env = {k: v for k, v in os.environ.items()
           if k not in ("PELLET_KEEP_INVERSES", "PELLET_PROF", "SAT_DUMP_NO_CACHE")}
    env.update(extra_env)
    if prof:
        env["PELLET_PROF"] = "1"
    try:
        done = subprocess.run([binaries[program]] + command + args + [path], env=env,
                              capture_output=True, timeout=spec["seconds"])
    except subprocess.TimeoutExpired:
        return None
    return None if done.returncode == STOPPED else done


files = sorted(glob.glob(os.path.join(directory, "*.ofn")))
same = differ = unanswered = failed = slower = 0
noted = set()
for path in files:
    for command in spec["commands"]:
        what = command[0] if command else name
        reference = run(command, spec["reference"], path, False)
        others = [run(command, one, path, spec["note"] is not None and i == 0)
                  for i, one in enumerate(spec["runs"])]
        if spec["note"] and others[0] is not None and re.search(
                spec["note"][0], others[0].stderr.decode(errors="replace"), re.MULTILINE):
            noted.add(path)
        codes = [None if r is None else r.returncode for r in [reference] + others]
        if any(c is not None and c not in ANSWERS for c in codes):
            failed += 1
            print("FAILED", what, path, "exit codes (reference first):", *codes)
            continue
        if reference is None or set(codes) == {DECLINED}:
            unanswered += 1
            continue
        differing = [one[0] for one, r in zip(spec["runs"], others)
                     if r is not None and not spec["agree"](reference, r, path)]
        if differing:
            differ += 1
            print("DIFF", what, path, "(%s)" % " ".join(differing))
        elif None in others:
            unanswered += 1
            if reference.returncode != DECLINED:
                slower += 1
                print("SLOWER (no answer where the reference has one)", what, path)
        else:
            same += 1
note = " (%d %s)" % (len(noted), spec["note"][1]) if spec["note"] else ""
print("%d files%s: same %d differ %d unanswered %d failed %d"
      % (len(files), note, same, differ, unanswered, failed))
sys.exit(1 if differ or failed or (spec["slower"] and slower) or not same + differ else 0)
