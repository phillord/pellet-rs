#!/usr/bin/env -S python3 -I
"""Differential test: classify ontologies with several reasoners and diff against Pellet.

Pellet (the oracle TSV, oracle/PelletTsv.java) is the ground truth. pellet-rs is the system
under test; whelk-rs, ELK (via ROBOT), hermit-rs and rustdl are cross-checks. Every reasoner
is normalised to the oracle TSV conventions (full IRIs; lines `consistent`, `unsat`, `sub`,
`type`; `sub` = all entailed named superclasses incl. equivalents and owl:Thing, for
satisfiable classes only, never reflexive) and compared section by section. A reasoner is
only judged on the sections it provides (whelk, ELK and hermit-rs give no `type` lines).

Usage:
  diff_reasoners.py [options] ONTOLOGY...      files; oracle TSV from --oracle-dir/STEM.tsv
                                               or ONTOLOGY with .tsv extension beside it
  diff_reasoners.py [options] --corpus [ID_SUBSTR]   manifest entries that have an oracle TSV
Options:
  -r, --reasoners LIST   comma list of pellet-rs,whelk,elk,hermit-rs,rustdl (default pellet-rs,whelk)
  --oracle-dir DIR       default corpus/data/oracle (ids `corpus/X` -> DIR/corpus/X.tsv)
  --timeout S            per reasoner run (default 120)
  --limit N              mismatch lines shown per reasoner and ontology (default 10)
  --out DIR              also keep each reasoner's normalised TSV as DIR/<stem>.<reasoner>.tsv
  --fail-on LIST         reasoners whose mismatch gives exit status 1 (default pellet-rs)
Imports: Pellet's oracle TSV reads the local import closure (corpus/data/imports/catalog.xml, made by
corpus/fetch_imports.py). Ontologies that declare imports (corpus/imports.lock.tsv, first_seen_in) are given
the same closure for every reasoner: pellet-rs gets `--catalog`, ELK runs `robot --catalog`, and whelk and
hermit-rs read a ROBOT merge of the closure (they do not follow imports themselves). rustdl is unavailable.
Binaries: $PELLET_RS, $WHELK, $ROBOT, $HERMIT override the default locations (see BIN below).
Default pellet-rs: the newest of target/release/pellet-rs here and in ../main; a warning is
printed if sources are newer than it. Build with `cargo build --release` in the worktree.
Before the first pellet-rs run the binary must pass a sanity check (`--version`, and classifying
oracle/samples/small.ofn to the expected TSV), else pellet-rs is reported ERROR for every ontology.
Output an adapter cannot recognise (no `consistent` line, no recognisable table) is ERROR, never
an empty hierarchy.
Outcomes per reasoner: OK, DIFF (n mismatching lines), DECLINED (outside what it supports),
UNAVAILABLE (adapter not implemented or binary missing), ERROR, TIMEOUT.
Exit status: 0 no mismatch among --fail-on, 1 a mismatch, ERROR or UNAVAILABLE there, 2 usage or missing oracle.
"""
import argparse, csv, functools, html, json, os, re, shutil, subprocess, sys, tempfile
import xml.etree.ElementTree as ET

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
}


class Skip(Exception):
    """The reasoner did not answer; `status` is the outcome to report."""
    def __init__(self, status, msg=""):
        super().__init__(msg)
        self.status = status


# ---------------------------------------------------------------- normalised result

class Classification:
    """consistent flag, unsat/sub sets, optional type set, optional vocabulary."""

    def __init__(self, consistent=True, unsat=(), sub=(), types=None, vocab=None):
        self.consistent, self.unsat, self.sub = consistent, set(unsat), set(sub)
        self.types, self.vocab = (None if types is None else set(types)), vocab

    @staticmethod
    def from_tsv(text, types=True):
        """Parse oracle TSV. Raises ValueError unless it has a `consistent` line and every
        non-blank line is a well-formed consistent/unsat/sub/type line."""
        c = Classification(types=set() if types else None)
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
            elif f[0] == "type" and types:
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

    def diff(self, truth):
        """Lines for what differs from `truth`, judged on the sections self provides.
        If self has a vocabulary, truth's pairs about classes outside it are not expected."""
        out = []
        if self.consistent != truth.consistent:
            out.append("consistent: got %s, Pellet %s" % (self.consistent, truth.consistent))
        if not (self.consistent and truth.consistent):
            return out
        known = (lambda x: True) if self.vocab is None else (lambda x: x in self.vocab)
        sections = [("unsat", self.unsat, {x for x in truth.unsat if known(x)}),
                    ("sub", self.sub, {p for p in truth.sub if known(p[0]) and known(p[1])})]
        if self.types is not None:
            sections.append(("type", self.types, truth.types))
        for name, got, want in sections:
            show = lambda x: x if isinstance(x, str) else " ".join(x)
            out += ["%s: missing %s" % (name, show(x)) for x in sorted(want - got)]
            out += ["%s: unexpected %s" % (name, show(x)) for x in sorted(got - want)]
        return out


def from_direct_axioms(equiv_groups, direct_subs):
    """Build the oracle-shaped result from a direct hierarchy: equivalence groups and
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

def run(cmd, timeout, name):
    if not os.path.exists(cmd[0]) and shutil.which(cmd[0]) is None:
        raise Skip("UNAVAILABLE", "%s not found (set its environment variable)" % cmd[0])
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Skip("TIMEOUT", "%s after %gs" % (name, timeout))
    return p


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
IMPORTS_CATALOG = os.path.join(REPO, "corpus", "data", "imports", "catalog.xml")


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


SAMPLE = os.path.join(REPO, "oracle", "samples", "small")  # .ofn ontology, .tsv expected result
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
                got = Classification.from_tsv(p.stdout, types=False)
                with open(SAMPLE + ".tsv") as f:
                    want = Classification.from_tsv(f.read())
                bad = p.returncode != 0 or got.diff(want)
            except ValueError as e:
                bad = e
            if bad:
                raise Skip("ERROR", "%s failed the sanity check on oracle/samples/small.ofn (%s); %s"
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
    if p.returncode == 2:
        raise Skip("DECLINED", last_line(p.stderr))
    if p.returncode != 0:
        raise Skip("ERROR", last_line(p.stderr))
    try:
        return Classification.from_tsv(p.stdout, types=False)
    except ValueError as e:
        raise Skip("ERROR", "pellet-rs output not recognised: %s" % e)


def whelk(path, timeout, work):
    path = as_format(path, work, ("owl", "owx", "rdf"), "whelk")
    p = run([BIN["whelk"], "-i", path, "--subsumptions", "--include-tautologies", "--include-owl-thing"],
            timeout, "whelk")
    if p.returncode != 0:
        raise Skip("ERROR", last_line(p.stderr))
    # whelk prints IRIs with XML entities still in them (`&apos;`); undo that, it is not a reasoning result
    lines = [l for l in html.unescape(p.stdout).splitlines() if l.strip()]
    if not lines or any(l.count("\t") != 1 for l in lines):
        raise Skip("ERROR", "whelk output not recognised: " + last_line(p.stdout))
    table = {tuple(l.split("\t")) for l in lines}
    if (THING, NOTHING) in table:
        return Classification(consistent=False)
    unsat = {a for a, b in table if b == NOTHING and a != NOTHING}
    sub = {(a, b) for a, b in table if a != b and a not in unsat and a != NOTHING and b != NOTHING
           and (a != THING or b != THING)}
    return Classification(True, unsat, sub, None, vocab={x for p in table for x in p} | {THING, NOTHING})


def elk(path, timeout, work):
    """ROBOT's ELK writes the direct inferred hierarchy (SubClassOf and EquivalentClasses
    between named classes, as OWL/XML); closed here."""
    out = os.path.join(work, "elk-inferred.owx")
    catalog = imports_catalog(path)
    p = run([BIN["robot"]] + (["--catalog", catalog] if catalog else []) +
            ["reason", "--reasoner", "ELK", "--input", path, "--axiom-generators", "SubClass EquivalentClass",
             "--exclude-tautologies", "true", "--equivalent-classes-allowed", "all", "--output", out],
            timeout, "robot")
    if p.returncode != 0:
        msg = last_line(p.stderr + p.stdout)
        # ROBOT refuses incoherent ontologies (unsatisfiable classes) outright
        raise Skip("DECLINED" if "unsatisfiable" in msg or "nconsistent" in msg else "ERROR", msg)
    ns = "{http://www.w3.org/2002/07/owl#}"
    try:
        root = ET.parse(out).getroot()
    except (ET.ParseError, OSError) as e:
        raise Skip("ERROR", "robot output not recognised: %s" % e)
    if root.tag != "{http://www.w3.org/2002/07/owl#}Ontology":
        raise Skip("ERROR", "robot output not recognised: root is %s" % root.tag)
    base = root.get("{http://www.w3.org/XML/1998/namespace}base", "")
    prefixes = {p.get("name"): p.get("IRI") for p in root.findall(ns + "Prefix")}
    def iri(e):
        if e.get("abbreviatedIRI"):
            pre, _, local = e.get("abbreviatedIRI").partition(":")
            return prefixes[pre] + local
        full = e.get("IRI")
        return base + full if full.startswith("#") else full
    named = lambda es: [iri(e) for e in es]
    equiv, subs = [], []
    for ax in root.findall(ns + "EquivalentClasses"):
        cs = ax.findall(ns + "Class")
        if len(cs) == len(list(ax)) and cs:
            equiv.append(named(cs))
    for ax in root.findall(ns + "SubClassOf"):
        cs = list(ax)
        if len(cs) == 2 and all(c.tag == ns + "Class" for c in cs):
            subs.append((iri(cs[0]), iri(cs[1])))
    return from_direct_axioms(equiv, subs)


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
        raise Skip("ERROR", "hermit-rs output not recognised: " + last_line(p.stdout))
    return from_direct_axioms(equiv, subs)


def rustdl(path, timeout, work):
    raise Skip("UNAVAILABLE", "rustdl has no classification command (only `consistent` and `subclass A B`); "
                              "needs a classification front end, see backlog")


ADAPTERS = {"pellet-rs": pellet_rs, "whelk": whelk, "elk": elk, "hermit-rs": hermit_rs, "rustdl": rustdl}


# ---------------------------------------------------------------- driver

def find_oracle(path, oracle_dir, entry_id=None):
    stem = os.path.splitext(os.path.basename(path))[0]
    cands = ([os.path.join(oracle_dir, entry_id + ".tsv")] if entry_id else []) + [
        os.path.join(oracle_dir, stem + ".tsv"), os.path.join(oracle_dir, "corpus", stem + ".tsv"),
        os.path.splitext(path)[0] + ".tsv"]
    return next((c for c in cands if os.path.isfile(c) and c != path), None)


def corpus_targets(substr, oracle_dir):
    """(id, ontology path, oracle path) for manifest entries that have an oracle TSV."""
    with open(os.path.join(REPO, "corpus", "manifest.json")) as f:
        manifest = json.load(f)
    for e in manifest["entries"]:
        if e["root"] != "data" or substr not in e["id"]:
            continue
        oracle = find_oracle(e["path"], oracle_dir, e["id"])
        if oracle:
            yield e["id"], os.path.join(REPO, "corpus", "data", e["path"]), oracle


def check(name, path, truth, args, work, keep):
    try:
        got = ADAPTERS[name](path, args.timeout, work)
    except Skip as s:
        return s.status, [str(s)] if str(s) else []
    if keep:
        with open("%s.%s.tsv" % (keep, name), "w") as f:
            f.write(got.to_tsv())
    lines = got.diff(truth)
    return ("DIFF" if lines else "OK"), lines


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("ontologies", nargs="*")
    ap.add_argument("--corpus", nargs="?", const="", metavar="ID_SUBSTR")
    ap.add_argument("-r", "--reasoners", default="pellet-rs,whelk")
    ap.add_argument("--oracle-dir", default=os.path.join(REPO, "corpus", "data", "oracle"))
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--out")
    ap.add_argument("--fail-on", default="pellet-rs")
    args = ap.parse_args()
    names = args.reasoners.split(",")
    bad = [n for n in names + args.fail_on.split(",") if n not in ADAPTERS]
    if bad or (not args.ontologies and args.corpus is None):
        ap.error("unknown reasoner %s" % bad if bad else "give ONTOLOGY files or --corpus")
    targets = []
    for o in args.ontologies:
        oracle = find_oracle(o, args.oracle_dir)
        if not oracle:
            print("%s: no oracle TSV (looked in %s and beside it); run oracle/run.sh" % (o, args.oracle_dir),
                  file=sys.stderr)
            return 2
        targets.append((os.path.basename(o), o, oracle))
    if args.corpus is not None:
        targets += list(corpus_targets(args.corpus, args.oracle_dir))
    if args.out:
        os.makedirs(args.out, exist_ok=True)
    tally = {n: {} for n in names}
    failed = False
    for tid, path, oracle in targets:
        try:
            with open(oracle) as f:
                truth = Classification.from_tsv(f.read())
        except ValueError as e:
            print("%s: bad oracle TSV %s: %s" % (tid, oracle, e), file=sys.stderr)
            return 2
        print("%s (%d sub, %d unsat)" % (tid, len(truth.sub), len(truth.unsat)))
        with tempfile.TemporaryDirectory() as work:
            for n in names:
                keep = os.path.join(args.out, tid.replace("/", "_")) if args.out else None
                status, lines = check(n, path, truth, args, work, keep)
                tally[n][status] = tally[n].get(status, 0) + 1
                failed |= status in ("DIFF", "ERROR", "UNAVAILABLE") and n in args.fail_on.split(",")
                print("  %-10s %s%s" % (n, status, " (%d)" % len(lines) if status == "DIFF" else
                                        (": " + lines[0] if lines else "")))
                for l in lines[:args.limit] if status == "DIFF" else []:
                    print("      " + l)
                if status == "DIFF" and len(lines) > args.limit:
                    print("      ... and %d more" % (len(lines) - args.limit))
    print("\nSummary over %d ontologies" % len(targets))
    for n in names:
        print("  %-10s %s" % (n, ", ".join("%s %d" % kv for kv in sorted(tally[n].items())) or "-"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
