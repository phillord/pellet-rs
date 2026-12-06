#!/usr/bin/env -S python3 -I
"""Differential test: classify ontologies with several reasoners and diff against Pellet.

Pellet (the gold standard TSV, gold-standard/PelletTsv.java) is the ground truth (but see --reference). pellet-rs is the system
under test; whelk-rs, ELK (gold-standard/ElkTsv.java on ROBOT's jar), hermit-rs and rustdl are cross-checks. Every reasoner
is normalised to the gold standard TSV conventions (full IRIs; lines `consistent`, `unsat`, `sub`,
`type`; `sub` = all entailed named superclasses incl. equivalents and owl:Thing, for
satisfiable classes only, never reflexive) and compared section by section. A reasoner is
only judged on the sections it provides: pellet-rs and ELK (gold-standard/ElkTsv.java) give `type` lines,
whelk, hermit-rs and rustdl none.

Usage:
  diff_reasoners.py [options] ONTOLOGY...      files; gold standard TSV from --gold-standard-dir/STEM.tsv
                                               or ONTOLOGY with .tsv extension beside it
  diff_reasoners.py [options] --corpus [ID_SUBSTR]   manifest entries that have an gold standard TSV
Options:
  -r, --reasoners LIST   comma list of pellet-rs,whelk,elk,hermit-rs,rustdl (default pellet-rs,whelk)
  --gold-standard-dir DIR       default corpus/data/gold-standard (ids `corpus/X` -> DIR/corpus/X.tsv)
  --timeout S            per reasoner run (default 120)
  --limit N              mismatch lines shown per reasoner and ontology (default 10)
  --out DIR              also keep each reasoner's normalised TSV as DIR/<stem>.<reasoner>.tsv
  --fail-on LIST         reasoners whose mismatch gives exit status 1 (default pellet-rs; may be empty)
  --reference NAME       for ontologies Pellet gives no gold standard for (GO, EFO, GALEN, NCIT): run reasoner
                         NAME first and compare the others with its answer (files only, not --corpus). Also
                         prints a line `compare FILE REASONER: M missing, E extra` (or the outcome, if it
                         did not answer) per reasoner, read by bench/night.py: `missing` is what NAME
                         entails and the reasoner does not, `extra` the reverse. Exit status 2 if NAME does
                         not answer.
Entailments are compared, not lines: a reasoner that finds a class unsatisfiable has all its
superclasses, and one that finds the ontology inconsistent has everything. Mismatch lines say
`missing` or `unexpected`, the missing ones first.
Imports: Pellet's gold standard TSV reads the local import closure (corpus/data/imports/catalog.xml, made by
corpus/fetch_imports.py; data directory $PELLET_DATA, default corpus/data). Ontologies that declare imports (corpus/imports.lock.tsv, first_seen_in) are given
the same closure for every reasoner: pellet-rs gets `--catalog`, and ELK, whelk and
hermit-rs and rustdl read a ROBOT merge of the closure (they do not follow imports themselves).
ELK's java heap is $ELK_XMX (default 3g).
rustdl is run as `classify --json --pair-timeout-ms 0` on OFN (anything else is converted with ROBOT, as its
own RDF reader does not report an incomplete parse), and is killed if its memory in use
exceeds $RUSTDL_MAX_GB GB (default 6). Not an answer: dropped axioms (DECLINED); a cut or
`consistency_undetermined` result, a non-zero exit or a kill (ERROR). Its output does not mention a class that is only below owl:Thing, so
that one line is not expected of it.
Binaries: $PELLET_RS, $WHELK, $ROBOT (also $ROBOT_JAR), $HERMIT, $RUSTDL override the default locations (see BIN below).
Default pellet-rs: the newest of target/release/pellet-rs here and in ../main; a warning is
printed if sources are newer than it. Build with `cargo build --release` in the worktree.
Before the first pellet-rs run the binary must pass a sanity check (`--version`, and classifying
gold-standard/samples/small.ofn to the expected TSV), else pellet-rs is reported ERROR for every ontology.
Output an adapter cannot recognise (no `consistent` line, no recognisable table) is ERROR, never
an empty hierarchy.
Outcomes per reasoner: OK, DIFF (n mismatching lines), DECLINED (outside what it supports),
UNAVAILABLE (binary or tool missing), ERROR, TIMEOUT.
Exit status: 0 no mismatch among --fail-on, 1 a mismatch, ERROR or UNAVAILABLE there, 2 usage or missing gold standard.
"""
import argparse, atexit, csv, functools, html, json, os, re, shutil, signal, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)


def find_root(start):
    """The `reasoners/` directory: the nearest ancestor of `start` that holds `pellet-rs/`
    (worktrees are `pellet-rs/main` and `pellet-rs/feature/NAME`)."""
    d = start
    while not os.path.isdir(os.path.join(d, "pellet-rs")):
        if os.path.dirname(d) == d:
            raise SystemExit("cannot find the reasoners/ directory above %s" % start)
        d = os.path.dirname(d)
    return d

ROOT = find_root(REPO)
THING = "http://www.w3.org/2002/07/owl#Thing"
NOTHING = "http://www.w3.org/2002/07/owl#Nothing"


BUILD_HINT = "build it with: cargo build --release   (in %s), or set $PELLET_RS" % REPO


def newest_existing(*paths):
    """The most recently modified existing path (the first one if none exists)."""
    found = [p for p in paths if os.path.exists(p)]
    return max(found, key=os.path.getmtime) if found else paths[0]


def source_mtime():
    """Latest modification time among this worktree's Rust sources and manifest."""
    times = [os.path.getmtime(os.path.join(REPO, "Cargo.toml"))] if os.path.exists(os.path.join(REPO, "Cargo.toml")) else []
    for d, _, files in os.walk(os.path.join(REPO, "src")):
        times += [os.path.getmtime(os.path.join(d, f)) for f in files if f.endswith(".rs")]
    return max(times, default=0)


BIN = {
    "pellet-rs": os.environ.get("PELLET_RS") or newest_existing(
        os.path.join(REPO, "target/release/pellet-rs"),
        os.path.join(ROOT, "pellet-rs/main/target/release/pellet-rs")),
    "whelk": os.environ.get("WHELK") or os.path.join(ROOT, "whelk-rs/master/target/release/whelk"),
    "robot": os.environ.get("ROBOT") or shutil.which("robot") or os.path.expanduser("~/bin/robot"),
    "hermit": os.environ.get("HERMIT") or os.path.join(ROOT, "hermit-rs/target/release/hermit"),
    "rustdl": os.environ.get("RUSTDL") or os.path.join(ROOT, "rustdl/target/release/rustdl"),
}


class Skip(Exception):
    """The reasoner did not answer; `status` is the outcome to report."""
    def __init__(self, status, msg=""):
        super().__init__(msg)
        self.status = status


# ---------------------------------------------------------------- normalised result

class Differences(list):
    """Mismatch lines, the missing entailments first; `missing` and `extra` count the two kinds."""

    def __init__(self, missing=(), extra=()):
        super().__init__([*missing, *extra])
        self.missing, self.extra = len(missing), len(extra)


class Classification:
    """consistent flag, unsat/sub sets, optional type set, optional vocabulary."""

    # Set when the answer is silent about classes that are only below owl:Thing: the classes it does
    # mention. `diff` then does not expect `sub X owl:Thing` for any other X.
    listed = None

    def __init__(self, consistent=True, unsat=(), sub=(), types=None, vocab=None, empty=False):
        """`empty`: the reasoner printed nothing at all, which is the right answer only for a flat
        hierarchy (no classes, or every class directly under owl:Thing, nothing unsatisfiable or
        equivalent); `diff` then demands that of Pellet's answer too."""
        self.consistent, self.unsat, self.sub, self.empty = consistent, set(unsat), set(sub), empty
        self.types, self.vocab = (None if types is None else set(types)), vocab

    @staticmethod
    def from_tsv(text):
        """Parse gold standard TSV. Raises ValueError unless it has a `consistent` line and every
        non-blank line is a well-formed consistent/unsat/sub/type line."""
        c = Classification(types=set())
        arity = {"consistent": 2, "unsat": 2, "sub": 3, "type": 3}
        seen = False
        for line in text.splitlines():
            if not line.strip():
                continue
            f = line.split("\t")
            if arity.get(f[0]) != len(f):
                raise ValueError("unrecognised line %r" % line[:80])
            if f[0] == "consistent":
                if f[1] not in ("true", "false"):
                    raise ValueError("bad consistent line %r" % line[:80])
                seen, c.consistent = True, f[1] == "true"
            elif f[0] == "unsat":
                c.unsat.add(f[1])
            elif f[0] == "sub":
                c.sub.add((f[1], f[2]))
            elif f[0] == "type":
                c.types.add((f[1], f[2]))
        if not seen:
            raise ValueError("no `consistent` line")
        return c

    def to_tsv(self):
        out = ["consistent\t%s" % str(self.consistent).lower()]
        if self.consistent:
            out += ["unsat\t" + x for x in sorted(self.unsat)]
            out += ["sub\t%s\t%s" % p for p in sorted(self.sub)]
            out += ["type\t%s\t%s" % p for p in sorted(self.types or ())]
        return "\n".join(out) + "\n"

    def diff(self, truth, ref="Pellet"):
        """The Differences from `truth` (the answer of `ref`) in what is entailed, judged on the sections
        both provide. If self has a vocabulary, truth's entailments about classes outside it are not
        expected."""
        if not (self.consistent and truth.consistent):
            # An inconsistent ontology entails everything: only the inconsistency itself differs.
            if self.consistent == truth.consistent:
                return Differences()
            line = "consistent: %s inconsistency (got consistent %s, %s %s)" % (
                "missing" if self.consistent else "unexpected", self.consistent, ref, truth.consistent)
            return Differences(missing=[line]) if self.consistent else Differences(extra=[line])
        missing, extra = [], []
        nonflat = [p for p in truth.sub if p[1] != THING]
        if self.empty and (truth.unsat or nonflat):
            missing.append("no output, but %s has %d unsat and %d non-owl:Thing sub lines"
                           % (ref, len(truth.unsat), len(nonflat)))
        known = (lambda x: True) if self.vocab is None else (lambda x: x in self.vocab)
        # whether answer `c` leaves the `sub` line `p` unsaid
        implicit = lambda c, p: p[1] == THING and c.listed is not None and p[0] not in c.listed
        # (section, got, want, whether self entails a wanted line it lacks, whether truth entails one it lacks):
        # an unsatisfiable class has no `sub` lines, but is below every class.
        sections = [("unsat", self.unsat, {x for x in truth.unsat if known(x)}, None, None),
                    ("sub", {p for p in self.sub if not implicit(truth, p)},
                     {p for p in truth.sub if known(p[0]) and known(p[1]) and not implicit(self, p)},
                     lambda p: p[0] in self.unsat, lambda p: p[0] in truth.unsat)]
        if self.types is not None and truth.types is not None:
            sections.append(("type", self.types, truth.types, None, None))
        show = lambda x: x if isinstance(x, str) else " ".join(x)
        for name, got, want, got_entails, truth_entails in sections:
            for out, kind, lines, entailed in ((missing, "missing", want - got, got_entails),
                                               (extra, "unexpected", got - want, truth_entails)):
                out += ["%s: %s %s" % (name, kind, show(x)) for x in sorted(lines)
                        if not (entailed and entailed(x))]
        return Differences(missing, extra)


def from_direct_axioms(equiv_groups, direct_subs):
    """Build the gold-standard-shaped result from a direct hierarchy: equivalence groups and
    (sub, super) pairs. Takes the transitive closure; classes equivalent to owl:Nothing are
    unsatisfiable and get no `sub` lines; every satisfiable class gets a `sub` to owl:Thing."""
    rep = {}
    def find(x):
        while rep.get(x, x) != x:
            x = rep[x]
        return x
    for g in equiv_groups:
        for x in g[1:]:
            rep[find(x)] = find(g[0])
    classes = {x for g in equiv_groups for x in g} | {x for p in direct_subs for x in p} | {THING, NOTHING}
    members = {}
    for x in classes:
        members.setdefault(find(x), set()).add(x)
    up = {}
    for a, b in direct_subs:
        up.setdefault(find(a), set()).add(find(b))
    def ancestors(r):
        seen, stack = set(), [r]
        while stack:
            for s in up.get(stack.pop(), ()):
                if s not in seen:
                    seen.add(s)
                    stack.append(s)
        return seen
    unsat_rep = find(NOTHING)
    if find(THING) == unsat_rep:
        return Classification(consistent=False)
    unsat = {x for x in members[unsat_rep] if x != NOTHING}
    sub = set()
    for r, ms in members.items():
        if r == unsat_rep:
            continue
        sups = ancestors(r) | {r, find(THING)}
        for a in ms:
            for s in sups:
                sub |= {(a, b) for b in members[s] if b != a and b != NOTHING}
    sub = {(a, b) for a, b in sub if a != THING or b != THING}
    return Classification(True, unsat, sub, None, vocab=classes)


# ---------------------------------------------------------------- adapters
# Each adapter: (path, timeout, workdir) -> Classification, or raises Skip.

def run(cmd, timeout, name, max_gb=None):
    """Run `cmd` and return the CompletedProcess; with `max_gb`, under that memory cap (`watch`)."""
    if not os.path.exists(cmd[0]) and shutil.which(cmd[0]) is None:
        raise Skip("UNAVAILABLE", "%s not found (set its environment variable)" % cmd[0])
    try:
        if max_gb:
            return watch(cmd, timeout, name, max_gb)
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Skip("TIMEOUT", "%s after %gs" % (name, timeout))
    return p


def resident_kb(pid):
    """Resident plus swapped memory of process `pid` in KB (0 once it has gone)."""
    try:
        with open("/proc/%d/status" % pid) as f:
            return sum(int(l.split()[1]) for l in f if l.startswith(("VmRSS:", "VmSwap:")))
    except OSError:
        return 0


def watch(cmd, timeout, name, max_gb):
    """subprocess.run, killing `cmd` (Skip ERROR) if its memory in use exceeds `max_gb` GB, polled. Not a
    ulimit: rustdl reserves 1 GB thread stacks that it hardly touches."""
    with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+") as err:
        deadline = time.monotonic() + timeout
        with subprocess.Popen(cmd, stdout=out, stderr=err) as p:
            try:
                while p.poll() is None:
                    if resident_kb(p.pid) > max_gb * 2**20:
                        raise Skip("ERROR", "%s exceeded its memory cap of %g GB" % (name, max_gb))
                    if time.monotonic() > deadline:
                        raise subprocess.TimeoutExpired(cmd, timeout)
                    time.sleep(0.02)
            finally:
                p.kill()  # nothing if it has exited
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(cmd, p.returncode, out.read(), err.read())


def as_format(path, work, wanted, name):
    """`path` itself if its extension is in `wanted` and it has no imports, else a ROBOT conversion to
    wanted[0], merging the local import closure in if it has imports."""
    ext = os.path.splitext(path)[1].lstrip(".").lower()
    catalog = imports_catalog(path)
    if ext in wanted and not catalog:
        return path
    out = os.path.join(work, "%s-input.%s" % (name, wanted[0]))
    verb = ["--catalog", catalog, "merge"] if catalog else ["convert"]
    p = run([BIN["robot"]] + verb + ["--input", path, "--output", out], 300, "robot " + verb[-1])
    if p.returncode != 0:
        raise Skip("ERROR", "robot: " + last_line(p.stderr or p.stdout))
    return out


IMPORTS_LOCK = os.path.join(REPO, "corpus", "imports.lock.tsv")
DATA = os.environ.get("PELLET_DATA") or os.path.join(REPO, "corpus", "data")  # gitignored: set it in a worktree
IMPORTS_CATALOG = os.path.join(DATA, "imports", "catalog.xml")


@functools.lru_cache(maxsize=None)
def importing_documents():
    """File names of the documents that declare imports (`first_seen_in` in the lock)."""
    try:
        with open(IMPORTS_LOCK) as f:
            return frozenset(r["first_seen_in"] for r in csv.DictReader(f, delimiter="\t") if r["first_seen_in"])
    except OSError:
        return frozenset()


def imports_catalog(path):
    """The local import catalog if the ontology at `path` declares imports (is a `first_seen_in`
    document in corpus/imports.lock.tsv, matched by file name), else None."""
    return IMPORTS_CATALOG if os.path.basename(path) in importing_documents() else None


def last_line(s):
    return (s.strip().splitlines() or ["(no output)"])[-1][:200]


SAMPLE = os.path.join(REPO, "gold-standard", "samples", "small")  # .ofn ontology, .tsv expected result
_sanity = {}


def pellet_rs_sanity(timeout):
    """Raise Skip unless the pellet-rs binary is a real, current classifier (checked once per
    binary): `--version` answers, and small.ofn classifies to exactly small.tsv."""
    exe = BIN["pellet-rs"]
    if exe not in _sanity:
        _sanity[exe] = None
        try:
            if not os.path.exists(exe):
                raise Skip("UNAVAILABLE", "pellet-rs not found at %s; %s" % (exe, BUILD_HINT))
            if os.path.getmtime(exe) < source_mtime() and not os.environ.get("PELLET_RS"):
                print("warning: %s is older than the sources in %s/src; %s" % (exe, REPO, BUILD_HINT),
                      file=sys.stderr)
            v = run([exe, "--version"], timeout, "pellet-rs --version")
            if v.returncode != 0 or not re.match(r"pellet-rs \S+", v.stdout):
                raise Skip("ERROR", "%s is not a working pellet-rs (--version gave %r); %s"
                           % (exe, last_line(v.stdout or v.stderr), BUILD_HINT))
            p = run([exe, "classify", "--format", "tsv", SAMPLE + ".ofn"], timeout, "pellet-rs sample")
            try:
                got = Classification.from_tsv(p.stdout)
                with open(SAMPLE + ".tsv") as f:
                    want = Classification.from_tsv(f.read())
                bad = p.returncode != 0 or got.diff(want)
            except ValueError as e:
                bad = e
            if bad:
                raise Skip("ERROR", "%s failed the sanity check on gold-standard/samples/small.ofn (%s); %s"
                           % (exe, last_line(p.stderr or p.stdout), BUILD_HINT))
        except Skip as s:
            # A timeout may be transient (a busy machine): let the next ontology try again.
            if s.status == "TIMEOUT":
                del _sanity[exe]
                raise
            _sanity[exe] = s
    if _sanity[exe]:
        raise Skip(_sanity[exe].status, str(_sanity[exe]))


def pellet_rs(path, timeout, work):
    pellet_rs_sanity(timeout)
    catalog = imports_catalog(path)
    p = run([BIN["pellet-rs"], "classify", "--format", "tsv"] + (["--catalog", catalog] if catalog else []) + [path],
            timeout, "pellet-rs")
    if p.returncode == 6:  # pellet-rs declined it (docs/exit-codes.md)
        raise Skip("DECLINED", last_line(p.stderr))
    if p.returncode != 0:
        raise Skip("ERROR", last_line(p.stderr))
    try:
        return Classification.from_tsv(p.stdout)
    except ValueError as e:
        raise Skip("ERROR", "pellet-rs output not recognised: %s" % e)


def whelk(path, timeout, work):
    # OWL/XML goes through ROBOT too: whelk resolves relative IRIs against xml:base differently from the
    # OWL API (Pellet's reader): base `...#` + `#X` gives `##X`, base `.../` + `#X` gives `.../#X`.
    path = as_format(path, work, ("owl", "rdf"), "whelk")
    p = run([BIN["whelk"], "-i", path, "--subsumptions", "--include-tautologies", "--include-owl-thing"],
            timeout, "whelk")
    if p.returncode != 0:
        raise Skip("ERROR", last_line(p.stderr))
    # whelk prints IRIs with XML entities still in them (`&apos;`); undo that, it is not a reasoning result
    lines = [l for l in html.unescape(p.stdout).splitlines() if l.strip()]
    if not lines and not p.stderr.strip():
        return Classification(vocab={THING, NOTHING}, empty=True)  # flat hierarchy: nothing to print
    if not lines or any(l.count("\t") != 1 for l in lines):
        raise Skip("ERROR", "whelk output not recognised: " + last_line(p.stdout))
    table = {tuple(l.split("\t")) for l in lines}
    if (THING, NOTHING) in table:
        return Classification(consistent=False)
    unsat = {a for a, b in table if b == NOTHING and a != NOTHING}
    sub = {(a, b) for a, b in table if a != b and a not in unsat and a != NOTHING and b != NOTHING
           and (a != THING or b != THING)}
    return Classification(True, unsat, sub, None, vocab={x for p in table for x in p} | {THING, NOTHING})


_elk_classes = {}


def robot_jar():
    """$ROBOT_JAR, else robot.jar next to the `robot` script."""
    robot = shutil.which(BIN["robot"]) or BIN["robot"]
    return os.environ.get("ROBOT_JAR") or os.path.join(os.path.dirname(os.path.realpath(robot)), "robot.jar")


def elk_command(xmx=None):
    """Command prefix that runs gold-standard/ElkTsv.java against the ELK inside ROBOT's jar (compiled once per
    process into a temporary directory), with java heap `xmx` (default $ELK_XMX, else 3g). Raises Skip if there
    is no jar or no javac."""
    if "cmd" not in _elk_classes:
        jar = robot_jar()
        if not os.path.exists(jar):
            raise Skip("UNAVAILABLE", "robot.jar not found at %s (set $ROBOT_JAR)" % jar)
        if shutil.which("javac") is None:
            raise Skip("UNAVAILABLE", "javac not found (needed to build gold-standard/ElkTsv.java)")
        classes = tempfile.mkdtemp(prefix="elktsv-")
        atexit.register(shutil.rmtree, classes, True)
        p = run(["javac", "-nowarn", "-cp", jar, "-d", classes, os.path.join(REPO, "gold-standard", "ElkTsv.java")], 300, "javac")
        if p.returncode != 0:
            raise Skip("ERROR", "cannot build ElkTsv: " + last_line(p.stderr))
        _elk_classes["cmd"] = ["java", "-cp", jar + os.pathsep + classes, "ElkTsv"]
    java, *rest = _elk_classes["cmd"]
    return [java, "-Xmx" + (xmx or os.environ.get("ELK_XMX") or "3g"), *rest]


def elk(path, timeout, work):
    """ELK through the OWL API (gold-standard/ElkTsv.java, same TSV as the Pellet gold standard). Not `robot reason`,
    which refuses incoherent ontologies. ELK also gives `type` lines."""
    cmd = elk_command()
    path = as_format(path, work, ("owx", "owl", "ofn", "rdf"), "elk")
    p = run(cmd + [path], timeout, "ELK")
    if p.returncode != 0:
        raise Skip("ERROR", next((l[:200] for l in p.stderr.splitlines() if "Exception" in l), last_line(p.stderr)))
    try:
        return Classification.from_tsv(p.stdout)
    except ValueError as e:
        raise Skip("ERROR", "ELK output not recognised: %s" % e)


def hermit_rs(path, timeout, work):
    """`hermit -c` prints the direct hierarchy as functional syntax with full IRIs."""
    path = as_format(path, work, ("ofn",), "hermit")
    p = run([BIN["hermit"], "-c", path], timeout, "hermit-rs")
    if p.returncode != 0:
        raise Skip("ERROR", last_line(p.stderr))
    # hermit-rs exits 0 after reporting failures: "It all went pear-shaped: <ExceptionName>: ..." on stderr
    if "InconsistentOntologyException" in p.stderr:
        return Classification(consistent=False)
    if "pear-shaped" in p.stderr:
        raise Skip("ERROR", last_line(p.stderr))
    equiv, subs = [], []
    for line in p.stdout.splitlines():
        m = re.match(r"\s*(EquivalentClasses|SubClassOf)\(\s*(.*?)\s*\)\s*$", line)
        if m:
            args = re.findall(r"<([^>]+)>", m.group(2))
            (equiv.append(args) if m.group(1) == "EquivalentClasses" else subs.append(tuple(args)))
    if not equiv and not subs:
        if not p.stdout.strip() and not p.stderr.strip():
            return Classification(vocab={THING, NOTHING}, empty=True)  # flat hierarchy: nothing to print
        raise Skip("ERROR", "hermit-rs output not recognised: " + last_line(p.stdout))
    return from_direct_axioms(equiv, subs)


def rust_failure(stderr):
    """The line of a Rust program's stderr that says why it died (with the next one, for a panic)."""
    lines = stderr.strip().splitlines()
    for i, l in enumerate(lines):
        if re.search(r"^Error:|panicked|memory allocation|overflowed its stack", l):
            return " ".join(lines[i:i + 2 if "panicked" in l else i + 1])[:200]
    return last_line(stderr)


def rustdl(path, timeout, work):
    """`rustdl classify --json`: unsatisfiable classes, equivalence groups and direct subsumptions."""
    path = as_format(path, work, ("ofn",), "rustdl")
    max_gb = float(os.environ.get("RUSTDL_MAX_GB") or 6)
    p = run([BIN["rustdl"], "classify", path, "--json", "--pair-timeout-ms", "0"], timeout, "rustdl", max_gb)
    if p.returncode < 0:
        raise Skip("ERROR", "rustdl killed by %s: %s" % (signal.Signals(-p.returncode).name, rust_failure(p.stderr)))
    if p.returncode != 0:
        raise Skip("ERROR", "rustdl exit %d: %s" % (p.returncode, rust_failure(p.stderr or p.stdout)))
    return from_rustdl_json(p.stdout)


def from_rustdl_json(text):
    """The Classification in `rustdl classify --json` output (schema 1). Raises Skip if the output is not
    that, or does not claim to be a whole answer about the whole ontology."""
    try:
        j = json.loads(text)
        if j["schema_version"] != 1:
            raise ValueError("schema_version %r" % j["schema_version"])
        # An inconsistency stands even if rustdl skipped or cut something: more axioms cannot undo it.
        if j["consistent"] is False:
            return Classification(consistent=False)
        if j["consistent"] is not True:
            raise ValueError("consistent %r" % j["consistent"])
        cut = [k for k in ("incomplete", "prep_timed_out", "conversion_timed_out", "parse_timed_out",
                           "consistency_undetermined") if j[k]]
        if cut:
            raise Skip("ERROR", "rustdl gave only a partial answer (%s)" % ", ".join(cut))
        if j["dropped"]:
            raise Skip("DECLINED", "rustdl dropped axioms: " + ", ".join(
                "%s x%s" % kv for kv in sorted(j["dropped"].items())))
        unsat = [[NOTHING, *j["unsatisfiable"]]] if j["unsatisfiable"] else []
        c = from_direct_axioms(j["equivalent_groups"] + unsat, [(a, b) for a, b in j["direct_subsumptions"]])
    except (ValueError, KeyError, TypeError) as e:
        raise Skip("ERROR", "rustdl output not recognised: %s %s" % (type(e).__name__, str(e)[:150]))
    c.listed, c.vocab = c.vocab, None
    return c


ADAPTERS = {"pellet-rs": pellet_rs, "whelk": whelk, "elk": elk, "hermit-rs": hermit_rs, "rustdl": rustdl}


# ---------------------------------------------------------------- driver

def find_gold_standard(path, gold_standard_dir, entry_id=None):
    stem = os.path.splitext(os.path.basename(path))[0]
    cands = ([os.path.join(gold_standard_dir, entry_id + ".tsv")] if entry_id else []) + [
        os.path.join(gold_standard_dir, stem + ".tsv"), os.path.join(gold_standard_dir, "corpus", stem + ".tsv"),
        os.path.splitext(path)[0] + ".tsv"]
    return next((c for c in cands if os.path.isfile(c) and c != path), None)


ROOTS = {"data": DATA,   # manifest roots; whelk-rs fixtures live in the workspace
         "whelk": os.environ.get("WHELK_RS_FIXTURES") or os.path.join(ROOT, "whelk-rs/master/src/data/inference-tests")}


def corpus_targets(substr, gold_standard_dir):
    """(id, ontology path, gold standard path) for manifest entries that have an gold standard TSV."""
    with open(os.path.join(REPO, "corpus", "manifest.json")) as f:
        manifest = json.load(f)
    for e in manifest["entries"]:
        base = ROOTS.get(e["root"])
        if base is None or substr not in e["id"]:
            continue
        gold_standard = find_gold_standard(e["path"], gold_standard_dir, e["id"])
        if gold_standard:
            yield e["id"], os.path.join(base, e["path"]), gold_standard


def answer(name, path, args, work, keep):
    """Run adapter `name`: (Classification, None, []) or (None, status, message lines)."""
    try:
        got = ADAPTERS[name](path, args.timeout, work)
    except Skip as s:
        return None, s.status, [str(s)] if str(s) else []
    if keep:
        with open("%s.%s.tsv" % (keep, name), "w") as f:
            f.write(got.to_tsv())
    return got, None, []


def check(name, path, truth, args, work, keep, ref="Pellet"):
    got, status, lines = answer(name, path, args, work, keep)
    if got is None:
        return status, lines
    lines = got.diff(truth, ref)
    return ("DIFF" if lines else "OK"), lines


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("ontologies", nargs="*")
    ap.add_argument("--corpus", nargs="?", const="", metavar="ID_SUBSTR")
    ap.add_argument("-r", "--reasoners", default="pellet-rs,whelk")
    ap.add_argument("--gold-standard-dir", default=os.path.join(DATA, "gold-standard"))
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--out")
    ap.add_argument("--fail-on", default="pellet-rs")
    ap.add_argument("--reference", metavar="NAME")
    args = ap.parse_args()
    ref = args.reference
    names = [n for n in args.reasoners.split(",") if n != ref]
    fail_on = [n for n in args.fail_on.split(",") if n]
    bad = [n for n in names + fail_on + ([ref] if ref else []) if n not in ADAPTERS]
    if bad or (not args.ontologies and args.corpus is None):
        ap.error("unknown reasoner %s" % bad if bad else "give ONTOLOGY files or --corpus")
    if ref and args.corpus is not None:
        ap.error("--reference takes ONTOLOGY files, not --corpus")
    targets = []
    for o in args.ontologies:
        gold_standard = None if ref else find_gold_standard(o, args.gold_standard_dir)
        if not (ref or gold_standard):
            print("%s: no gold standard TSV (looked in %s and beside it); run gold-standard/run.sh" % (o, args.gold_standard_dir),
                  file=sys.stderr)
            return 2
        targets.append((os.path.basename(o), o, gold_standard))
    if args.corpus is not None:
        targets += list(corpus_targets(args.corpus, args.gold_standard_dir))
    if args.out:
        os.makedirs(args.out, exist_ok=True)
    tally = {n: {} for n in names}
    failed = no_reference = False
    for tid, path, gold_standard in targets:
        keep = os.path.join(args.out, tid.replace("/", "_")) if args.out else None
        with tempfile.TemporaryDirectory() as work:
            if ref:
                truth, status, lines = answer(ref, path, args, work, keep)
                if truth is None:
                    print("compare %s reference %s: %s %s" % (tid, ref, status, " ".join(lines)), flush=True)
                    no_reference = True
                    continue
            else:
                try:
                    with open(gold_standard) as f:
                        truth = Classification.from_tsv(f.read())
                except ValueError as e:
                    print("%s: bad gold standard TSV %s: %s" % (tid, gold_standard, e), file=sys.stderr)
                    return 2
            print("%s (%d sub, %d unsat)" % (tid, len(truth.sub), len(truth.unsat)), flush=True)
            for n in names:
                status, lines = check(n, path, truth, args, work, keep, ref or "Pellet")
                tally[n][status] = tally[n].get(status, 0) + 1
                failed |= status in ("DIFF", "ERROR", "UNAVAILABLE") and n in fail_on
                print("  %-10s %s%s" % (n, status, " (%d)" % len(lines) if status == "DIFF" else
                                        (": " + lines[0] if lines else "")))
                for l in lines[:args.limit] if status == "DIFF" else []:
                    print("      " + l)
                if status == "DIFF" and len(lines) > args.limit:
                    print("      ... and %d more" % (len(lines) - args.limit))
                if ref:
                    verdict = ("%d missing, %d extra" % (lines.missing, lines.extra) if status in ("OK", "DIFF")
                               else " ".join([status, *lines]))
                    print("compare %s %s: %s" % (tid, n, verdict))
                sys.stdout.flush()  # a killed night job keeps what was answered
    print("\nSummary over %d ontologies" % len(targets))
    for n in names:
        print("  %-10s %s" % (n, ", ".join("%s %d" % kv for kv in sorted(tally[n].items())) or "-"))
    return 2 if no_reference else 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
