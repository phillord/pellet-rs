"""Tests for diff_reasoners.py with fake reasoner binaries: python3 conformance/test_diff_reasoners.py"""
import argparse, contextlib, io, json, os, stat, sys, tempfile, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import diff_reasoners as d  # noqa: E402

SMALL_OFN = d.SAMPLE + ".ofn"
SMALL_TSV = d.SAMPLE + ".tsv"
ARGS = argparse.Namespace(timeout=30)


def fake(directory, name, body):
    path = os.path.join(directory, name)
    with open(path, "w") as f:
        f.write("#!/bin/sh\n" + body)
    os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
    return path


def truth():
    with open(SMALL_TSV) as f:
        return d.Classification.from_tsv(f.read())


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        saved, saved_sanity = dict(d.BIN), dict(d._sanity)
        d._sanity.clear()
        self.addCleanup(lambda: (d.BIN.update(saved), d._sanity.clear(), d._sanity.update(saved_sanity)))
        os.environ["PELLET_RS"] = "1"  # silence the stale-source warning
        self.addCleanup(os.environ.pop, "PELLET_RS", None)

    def run_check(self, name, bin_path):
        d.BIN["pellet-rs" if name == "pellet-rs" else name] = bin_path
        return d.check(name, SMALL_OFN, truth(), ARGS, self.tmp.name, None)


class TsvParsing(unittest.TestCase):
    def test_empty_and_stub_text_rejected(self):
        for text in ["", "not implemented yet\n", "sub\ta\tb\n", "consistent\tmaybe\n"]:
            with self.assertRaises(ValueError, msg=text):
                d.Classification.from_tsv(text)

    def test_valid(self):
        c = d.Classification.from_tsv("consistent\ttrue\nsub\ta\tb\n")
        self.assertEqual(c.sub, {("a", "b")})


class PelletRs(Base):
    def test_stub_binary_is_error_not_empty_hierarchy(self):
        stub = fake(self.tmp.name, "stub", "echo 'not implemented yet'\nexit 0\n")
        status, lines = self.run_check("pellet-rs", stub)
        self.assertEqual(status, "ERROR")
        self.assertIn("cargo build", lines[0])

    def test_missing_binary_is_unavailable_with_hint(self):
        status, lines = self.run_check("pellet-rs", os.path.join(self.tmp.name, "nope"))
        self.assertEqual(status, "UNAVAILABLE")
        self.assertIn("cargo build", lines[0])

    def test_refused_incomplete_parse_is_declined_not_ok(self):
        # as pellet-rs: exit 6 naming the file, nothing on stdout, for the sanity sample and the rest
        refuses = fake(self.tmp.name, "refuses",
                       'case "$1" in --version) echo "pellet-rs 0.1.0";; *) case "$4" in *small.ofn) cat %s;; '
                       '*) echo "pellet-rs: $4: incomplete RDF parse" >&2; exit 6;; esac;; esac\n' % SMALL_TSV)
        other = os.path.join(self.tmp.name, "partial.owl")
        open(other, "w").close()
        d.BIN["pellet-rs"] = refuses
        status, lines = d.check("pellet-rs", other, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "DECLINED")
        self.assertIn("incomplete RDF parse", lines[0])

    def test_good_binary_ok(self):
        good = fake(self.tmp.name, "good",
                    'case "$1" in --version) echo "pellet-rs 0.1.0";; *) cat %s;; esac\n' % SMALL_TSV)
        self.assertEqual(self.run_check("pellet-rs", good), ("OK", []))

    def test_wrong_answer_is_diff_not_ok(self):
        # passes --version, answers the sanity sample correctly, but drops everything elsewhere
        bad = fake(self.tmp.name, "wrong",
                   'case "$1" in --version) echo "pellet-rs 0.1.0";; *) '
                   'case "$4" in *small.ofn) cat %s;; *) echo "consistent\ttrue";; esac;; esac\n' % SMALL_TSV)
        other = os.path.join(self.tmp.name, "other.ofn")
        open(other, "w").close()
        d.BIN["pellet-rs"] = bad
        status, _ = d.check("pellet-rs", other, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "DIFF")

    def test_garbage_on_real_run_is_error(self):
        bad = fake(self.tmp.name, "garbage",
                   'case "$1" in --version) echo "pellet-rs 0.1.0";; *) '
                   'case "$4" in *small.ofn) cat %s;; *) echo "hello";; esac;; esac\n' % SMALL_TSV)
        other = os.path.join(self.tmp.name, "other.ofn")
        open(other, "w").close()
        d.BIN["pellet-rs"] = bad
        status, lines = d.check("pellet-rs", other, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "ERROR")
        self.assertIn("not recognised", lines[0])

    def test_exit_6_is_declined(self):
        dec = fake(self.tmp.name, "decl",
                   'case "$1" in --version) echo "pellet-rs 0.1.0";; *) '
                   'case "$4" in *small.ofn) cat %s;; *) echo "outside EL" >&2; exit 6;; esac;; esac\n' % SMALL_TSV)
        other = os.path.join(self.tmp.name, "other.ofn")
        open(other, "w").close()
        d.BIN["pellet-rs"] = dec
        self.assertEqual(d.check("pellet-rs", other, truth(), ARGS, self.tmp.name, None)[0], "DECLINED")


class OtherAdapters(Base):
    def test_whelk_bad_output_is_error(self):
        bad = fake(self.tmp.name, "whelk", "echo 'not implemented yet'\n")
        self.assertEqual(self.run_check("whelk", bad)[0], "ERROR")

    def test_empty_output_is_right_only_for_a_flat_hierarchy(self):
        silent = fake(self.tmp.name, "whelk", "exit 0\n")
        status, lines = self.run_check("whelk", silent)  # small.ofn has classes and subsumptions
        self.assertEqual(status, "DIFF")
        self.assertIn("no output", lines[0])
        flat = d.Classification(sub={("http://x/A", d.THING)})
        self.assertEqual(d.Classification(vocab=set(), empty=True).diff(flat), [])
        deep = d.Classification(sub={("http://x/A", "http://x/B")})
        self.assertEqual(len(d.Classification(vocab=set(), empty=True).diff(deep)), 1)

    def test_hermit_empty_output_is_judged_the_same_way(self):
        d.BIN["hermit"] = fake(self.tmp.name, "hermit", "exit 0\n")
        self.assertEqual(d.check("hermit-rs", SMALL_OFN, truth(), ARGS, self.tmp.name, None)[0], "DIFF")

    def test_hermit_bad_output_is_error(self):
        bad = fake(self.tmp.name, "hermit", "echo 'nothing useful'\n")
        d.BIN["hermit"] = bad
        status, _ = d.check("hermit-rs", SMALL_OFN, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "ERROR")

    def fake_elk(self, body):
        """Run ELK as `fake <file>` instead of java -cp ... ElkTsv."""
        d._elk_classes["cmd"] = [fake(self.tmp.name, "elk", body)]
        self.addCleanup(d._elk_classes.clear)

    def test_elk_bad_output_is_error(self):
        self.fake_elk("echo 'nothing useful'\n")
        status, _ = d.check("elk", SMALL_OFN, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "ERROR")

    def test_elk_tsv_is_compared_including_types(self):
        indiv = os.path.join(os.path.dirname(SMALL_TSV), "indiv.tsv")
        with open(indiv) as f:
            want = d.Classification.from_tsv(f.read())
        self.fake_elk("cat %s\n" % indiv)
        self.assertEqual(d.check("elk", SMALL_OFN, want, ARGS, self.tmp.name, None)[0], "OK")
        # ELK judged on `type`: dropping the type lines is a DIFF
        self.fake_elk("grep -v '^type' %s\n" % indiv)
        status, lines = d.check("elk", SMALL_OFN, want, ARGS, self.tmp.name, None)
        self.assertEqual(status, "DIFF")
        self.assertTrue(all(l.startswith("type: missing") for l in lines))

    def test_elk_reports_unsatisfiable_classes_instead_of_declining(self):
        self.fake_elk("printf 'consistent\\ttrue\\nunsat\\thttp://x/A\\n'\n")
        status, lines = d.check("elk", SMALL_OFN, truth(), ARGS, self.tmp.name, None)
        self.assertEqual(status, "DIFF")
        self.assertIn("unsat: unexpected http://x/A", lines)


class Rustdl(Base):
    A, B, C, LONE = ("http://x/" + n for n in ("A", "B", "C", "Lone"))

    def check(self, truth, body=None, **fields):
        """Outcome against `truth` of a fake rustdl printing the JSON `fields` give, or running `body`."""
        out = {"schema_version": 1, "consistent": True, "incomplete": False, "prep_timed_out": False,
               "conversion_timed_out": False, "parse_timed_out": False, "consistency_undetermined": False,
               "unsatisfiable": [], "equivalent_groups": [], "direct_subsumptions": [], "dropped": {}, **fields}
        d.BIN["rustdl"] = fake(self.tmp.name, "rustdl", body or "cat <<'END'\n%s\nEND\n" % json.dumps(out))
        return d.check("rustdl", SMALL_OFN, truth, ARGS, self.tmp.name, None)

    def full(self):
        A, B, C, T = self.A, self.B, self.C, d.THING
        return d.Classification(True, ["http://x/U"], [(A, B), (A, C), (B, C), (C, B), (A, T), (B, T), (C, T),
                                                        (self.LONE, T)])

    def test_hierarchy_equivalences_and_unsatisfiable_classes(self):
        # Lone is only below owl:Thing, so rustdl does not mention it
        self.assertEqual(self.check(self.full(), unsatisfiable=["http://x/U"], equivalent_groups=[[self.B, self.C]],
                                    direct_subsumptions=[[self.A, self.B]]), ("OK", []))

    def test_a_lost_superclass_of_an_unmentioned_class_is_missing(self):
        status, lines = self.check(d.Classification(sub=[(self.A, self.B), (self.A, d.THING)]))
        self.assertEqual((status, lines), ("DIFF", ["sub: missing %s %s" % (self.A, self.B)]))

    def test_a_lost_unsatisfiable_class_is_missing(self):
        self.assertEqual(self.check(d.Classification(unsat=["http://x/U"]))[0], "DIFF")

    def test_rustdl_as_the_reference_leaves_the_same_lines_unsaid(self):
        ref = d.from_rustdl_json(json.dumps({
            "schema_version": 1, "consistent": True, "incomplete": False, "prep_timed_out": False,
            "conversion_timed_out": False, "parse_timed_out": False, "consistency_undetermined": False,
            "unsatisfiable": [], "equivalent_groups": [], "direct_subsumptions": [], "dropped": {}}))
        self.assertEqual(d.Classification(sub=[(self.LONE, d.THING)]).diff(ref, "rustdl"), [])

    def test_inconsistent(self):
        none = d.Classification(consistent=False)
        self.assertEqual(self.check(none, consistent=False, unsatisfiable=[self.A]), ("OK", []))
        self.assertEqual(self.check(self.full(), consistent=False)[0], "DIFF")

    def test_partial_answers_are_errors(self):
        for flag in ("incomplete", "prep_timed_out", "conversion_timed_out", "parse_timed_out",
                     "consistency_undetermined"):
            status, lines = self.check(d.Classification(), **{flag: True})
            self.assertEqual(status, "ERROR", flag)
            self.assertIn(flag, lines[0])

    def test_dropped_axioms_are_declined(self):
        status, lines = self.check(d.Classification(), dropped={"HasKey: unsupported axiom (HasKey)": 1})
        self.assertEqual(status, "DECLINED")
        self.assertIn("HasKey", lines[0])

    def test_failures_are_not_answers(self):
        flat = d.Classification()
        for body in ("exit 0\n", "echo unknown; exit 3\n", "echo hello\n", "echo '[]'\n",
                     "echo '{\"schema_version\": 1, \"consistent\": true}'\n",
                     "echo '{\"schema_version\": 2, \"consistent\": false}'\n",
                     "echo 'memory allocation of 64 bytes failed' >&2; kill -ABRT $$\n", "kill -KILL $$\n"):
            self.assertEqual(self.check(flat, body)[0], "ERROR", body)

    def test_the_reason_for_a_crash_is_reported(self):
        body = "printf \"thread 'main' panicked at x.rs:1:\\nboom\\nnote: RUST_BACKTRACE\\n\" >&2; exit 101\n"
        status, lines = self.check(d.Classification(), body)
        self.assertEqual(status, "ERROR")
        self.assertIn("boom", lines[0])

    def test_timeout(self):
        args = argparse.Namespace(timeout=0.2)
        d.BIN["rustdl"] = fake(self.tmp.name, "rustdl", "exec sleep 5\n")
        self.assertEqual(d.check("rustdl", SMALL_OFN, truth(), args, self.tmp.name, None)[0], "TIMEOUT")

    def test_memory_is_capped(self):
        body = """exec python3 -I -c 'import time; x = b"x" * (300 << 20); time.sleep(20)'\n"""
        with mock.patch.dict(os.environ, RUSTDL_MAX_GB="0.1"):
            status, lines = self.check(d.Classification(), body)
        self.assertEqual(status, "ERROR")
        self.assertIn("exceeded its memory cap of 0.1 GB", lines[0])

    def test_reserved_but_unused_memory_is_not_capped(self):
        body = """exec python3 -I -c 'import mmap, sys; m = mmap.mmap(-1, 1 << 30); sys.exit(7)'\n"""
        with mock.patch.dict(os.environ, RUSTDL_MAX_GB="0.1"):
            self.assertIn("exit 7", self.check(d.Classification(), body)[1][0])

    def test_missing_binary_is_unavailable(self):
        d.BIN["rustdl"] = os.path.join(self.tmp.name, "nope")
        self.assertEqual(d.check("rustdl", SMALL_OFN, truth(), ARGS, self.tmp.name, None)[0], "UNAVAILABLE")


class Entailments(unittest.TestCase):
    """Differences are of entailments, split into missing and extra ones."""

    @staticmethod
    def answer(unsat=(), sub=(), consistent=True):
        return d.Classification(consistent, unsat, sub)

    def check(self, got, truth, missing, extra):
        found = got.diff(truth)
        self.assertEqual((found[:found.missing], found[found.missing:]), (missing, extra))
        self.assertEqual(found.extra, len(extra))

    def test_lost_and_new_subsumptions_are_counted_apart(self):
        self.check(self.answer(sub=[("A", "C")]), self.answer(sub=[("A", "B")]),
                   ["sub: missing A B"], ["sub: unexpected A C"])

    def test_a_newly_unsatisfiable_class_misses_none_of_its_superclasses(self):
        truth = self.answer(sub=[("A", "B"), ("A", d.THING), ("B", d.THING)])
        got = self.answer(unsat=["A"], sub=[("B", d.THING)])
        self.check(got, truth, [], ["unsat: unexpected A"])
        self.check(truth, got, ["unsat: missing A"], [])

    def test_a_lost_equivalence_is_missing(self):
        self.check(self.answer(sub=[("A", "B")]), self.answer(sub=[("A", "B"), ("B", "A")]), ["sub: missing B A"], [])

    def test_inconsistency_entails_everything(self):
        full, none = self.answer(unsat=["U"], sub=[("A", "B")]), self.answer(consistent=False)
        self.check(none, full, [], ["consistent: unexpected inconsistency (got consistent False, Pellet True)"])
        self.check(full, none, ["consistent: missing inconsistency (got consistent True, Pellet False)"], [])
        self.check(none, none, [], [])


class Reference(Base):
    """--reference: another reasoner's answer stands in for the missing gold standard."""

    def run_main(self, elk_body, pellet_body):
        indiv = os.path.join(os.path.dirname(SMALL_TSV), "indiv.tsv")
        real = d.elk_command
        self.addCleanup(setattr, d, "elk_command", real)
        elk = fake(self.tmp.name, "elk", elk_body % {"tsv": indiv})
        d.elk_command = lambda: [elk]
        d.BIN["pellet-rs"] = fake(
            self.tmp.name, "pellet-rs",
            'case "$1" in --version) echo "pellet-rs 0.1.0";; *) case "$4" in *small.ofn) cat %s;; *) %s;; esac;; esac\n'
            % (SMALL_TSV, pellet_body % {"tsv": indiv}))
        other = os.path.join(self.tmp.name, "big.ofn")
        open(other, "w").close()
        out = io.StringIO()
        argv = ["diff_reasoners.py", "--reference", "elk", "-r", "pellet-rs", "--fail-on", "", other]
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            rc = d.main()
        return rc, out.getvalue()

    def test_pellet_rs_types_are_compared_with_the_reference(self):
        rc, out = self.run_main("cat %(tsv)s\n", "cat %(tsv)s")
        self.assertIn("compare big.ofn pellet-rs: 0 missing, 0 extra", out)
        rc, out = self.run_main("cat %(tsv)s\n", "grep -v '^type' %(tsv)s")
        self.assertEqual(rc, 0)  # --fail-on is empty
        self.assertIn("compare big.ofn pellet-rs: 6 missing, 0 extra", out)
        self.assertIn("type: missing", out)

    def test_reasoner_that_does_not_answer_has_a_compare_line_without_a_count(self):
        _, out = self.run_main("cat %(tsv)s\n", "exit 6")
        self.assertIn("compare big.ofn pellet-rs: DECLINED", out)

    def test_silent_reference_is_exit_2(self):
        rc, out = self.run_main("exit 1\n", "cat %(tsv)s")
        self.assertEqual(rc, 2)
        self.assertIn("reference elk: ERROR", out)


class ExitStatus(Base):
    def test_stub_pellet_rs_gives_exit_1(self):
        stub = fake(self.tmp.name, "stub", "echo 'not implemented yet'\n")
        old = sys.argv
        sys.argv = ["diff_reasoners.py", "-r", "pellet-rs", SMALL_OFN]
        d.BIN["pellet-rs"] = stub
        try:
            with open(os.devnull, "w") as null:
                saved, sys.stdout = sys.stdout, null
                try:
                    rc = d.main()
                finally:
                    sys.stdout = saved
        finally:
            sys.argv = old
        self.assertEqual(rc, 1)


class Imports(Base):
    def test_catalog_only_for_ontologies_that_declare_imports(self):
        self.assertEqual(d.imports_catalog("/x/corpus/FAO.owl"), d.IMPORTS_CATALOG)
        self.assertIsNone(d.imports_catalog(SMALL_OFN))

    def test_pellet_rs_gets_the_catalog_only_with_imports(self):
        log = os.path.join(self.tmp.name, "args.log")
        rec = fake(self.tmp.name, "rec",
                   'case "$1" in --version) echo "pellet-rs 0.1.0";; *) echo "$@" >> %s; cat %s;; esac\n'
                   % (log, SMALL_TSV))
        d.BIN["pellet-rs"] = rec
        for name in ("FAO.owl", "other.ofn"):
            d.check("pellet-rs", os.path.join(self.tmp.name, name), truth(), ARGS, self.tmp.name, None)
        with open(log) as f:
            calls = [l for l in f.read().splitlines() if "small" not in l]
        self.assertEqual(calls[0].split()[:4], ["classify", "--format", "tsv", "--catalog"])
        self.assertIn(d.IMPORTS_CATALOG, calls[0])
        self.assertNotIn("--catalog", calls[1])

    def test_whelk_reads_a_robot_merge_of_the_closure(self):
        log = os.path.join(self.tmp.name, "robot.log")
        robot = fake(self.tmp.name, "robot", 'echo "$@" > %s\nexit 1\n' % log)
        d.BIN["robot"] = robot
        with self.assertRaises(d.Skip):
            d.as_format("/x/FAO.owl", self.tmp.name, ("owl",), "whelk")
        with open(log) as f:
            self.assertTrue(f.read().startswith("--catalog %s merge" % d.IMPORTS_CATALOG))
        self.assertEqual(d.as_format("/x/other.owl", self.tmp.name, ("owl",), "whelk"), "/x/other.owl")


class Hierarchy(unittest.TestCase):
    def test_deep_chain_does_not_overflow_the_stack(self):
        c = d.from_direct_axioms([], [("C%d" % i, "C%d" % (i + 1)) for i in range(3000)])
        self.assertIn(("C0", "C2999"), c.sub)


class BinaryLocation(unittest.TestCase):
    def test_root_is_the_directory_holding_pellet_rs(self):
        with tempfile.TemporaryDirectory() as t:
            for wt in ("pellet-rs/main", "pellet-rs/feature/x"):
                os.makedirs(os.path.join(t, wt, "conformance"))
                self.assertEqual(d.find_root(os.path.join(t, wt, "conformance")), t)

    def test_newest_existing_prefers_fresher(self):
        with tempfile.TemporaryDirectory() as t:
            old, new = os.path.join(t, "old"), os.path.join(t, "new")
            for p, m in ((old, 1000), (new, 2000)):
                open(p, "w").close()
                os.utime(p, (m, m))
            self.assertEqual(d.newest_existing(old, new), new)
            self.assertEqual(d.newest_existing(os.path.join(t, "x"), old), old)


if __name__ == "__main__":
    unittest.main()
