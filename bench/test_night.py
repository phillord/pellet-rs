#!/usr/bin/env python3
"""Unit tests for bench/night.py's pure parts: python3 bench/test_night.py"""
import os, sys, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import night


class RunCappedTests(unittest.TestCase):
    """run_bench.run_capped: a polled resident-memory cap, not an address-space limit (TASK-319)."""

    def run_py(self, code, seconds=20, max_gb=1):
        with open(os.devnull, "w") as o:
            st, ru, killed, oom = night.rb.run_capped([sys.executable, "-c", code], o, o, seconds, max_gb)
        return os.waitstatus_to_exitcode(st), killed, oom

    def test_large_address_space_with_little_resident_memory_is_fine(self):
        # 4 GB reserved but untouched: RLIMIT_AS at 1 GB would make this fail.
        self.assertEqual(self.run_py("import mmap; m = mmap.mmap(-1, 4 << 30); m[0] = 1"), (0, False, False))

    def test_resident_memory_over_the_cap_is_killed(self):
        rc, killed, oom = self.run_py("import time; b = bytearray(300 << 20); time.sleep(20)", max_gb=0.1)
        self.assertEqual((rc, killed, oom), (-9, False, True))

    def test_timeout(self):
        self.assertEqual(self.run_py("import time; time.sleep(20)", seconds=0.3), (-9, True, False))


class NightTests(unittest.TestCase):
    def test_queue_line(self):
        self.assertEqual(night.parse_queue_line('bench/GO tool=rustdl extra="--no-caches" # TASK-9'),
                         ("bench/GO", {"tool": "rustdl", "extra": "--no-caches"}, "TASK-9"))
        self.assertIsNone(night.parse_queue_line("  # only a comment"))

    def test_bad_queue_lines_do_not_stop_a_run(self):
        import tempfile
        bad = ['bench/GO timeout=1h', 'bench/GO tool=nope', 'bench/GO extra="--x', 'bench/GO --no-caches',
               'bench/GO mem=lots']
        for line in bad:
            with self.assertRaises(ValueError, msg=line):
                night.parse_queue_line(line)
        class A: pass
        a = A()
        a.rundir, a.job_timeout = "/x", 900
        with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
            f.write("\n".join(bad + ["bench/GO"]) + "\n")
            f.flush()
            a.queue = f.name
            entries = {"bench/GO": {"id": "bench/GO", "path": "bench-corpus/GO.ofn"}}
            jobs = night.queue_jobs(a, entries, set(), 60)
        self.assertEqual([j.skip.startswith("bad queue line") for j in jobs[:len(bad)]], [True] * len(bad))
        self.assertEqual(jobs[-1].queue_line, "bench/GO")

    def test_enqueue_keeps_extra_arguments_together(self):
        # what the shell passes for `extra="--no-caches --no-cd"`
        line = night.queue_line(["bench/GO", "extra=--no-caches --no-cd", "# note"])
        self.assertEqual(night.parse_queue_line(line)[1], {"extra": "--no-caches --no-cd"})
        whole = 'bench/GO extra="--a --b" # n'
        self.assertEqual(night.queue_line([whole]), whole)

    def test_a_repeated_request_leaves_the_queue_once_per_run(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            queue = os.path.join(d, "queue.txt")
            with open(queue, "w") as f:
                f.write("a\n# c\na\nb\n")
            night.consume(queue, ["a"])
            with open(queue) as f:
                self.assertEqual(f.read(), "# c\na\nb\n")

    def test_java_timeout_is_inside_the_job_limit(self):
        self.assertEqual(night.java_timeout(900), "840")
        for limit in (30, 45.5, 100, 120):
            self.assertLess(int(night.java_timeout(limit)), limit)

    def test_compare(self):
        row = lambda cs, w: dict(tool="pellet-rs", job="bench/GO", status="ok", checksum=cs, wall_s=str(w))
        res = lambda cs, w: dict(status="ok", checksum=cs, wall=w)
        key = ("pellet-rs", "bench/GO")
        self.assertEqual(night.compare([], key, res("a", 10)), "new")
        self.assertEqual(night.compare([row("a", 100)], key, res("a", 102)), "same")
        self.assertEqual(night.compare([row("a", 100)], key, res("b", 100)), "CHANGED")
        self.assertEqual(night.compare([row("a", 100)], key, res("a", 200)), "same,slower")
        self.assertEqual(night.compare([row("a", 100)], key, dict(status="timeout", checksum="-", wall=9)), "-")

    LINES = ["test result: ok. 1 passed; 0 failed",
             "conformance [w3c EL (pellet-rs)]: 83 cases: 66 pass, 0 fail, 0 known fail, 0 unexpected pass, 17 skip",
             "conformance [pellet-rs]: 231 cases: 172 pass, 0 fail, 5 known fail, 0 unexpected pass, 54 skip",
             "agree 126 | known disagreement 5 | DISAGREE 0 | timeout 0 | declined 2 | skipped 8 | FAILED 0",
             "roundtrip: 226 documents: same 170 | known 14 | DIFFER 0 | FAILED 0 | skipped 42 | unexpected-same 0",
             "random merge 12: 2000 ontologies, 3 differ",
             "classification: compared 176, differing 1, not compared 2, over budget 5"]

    def test_parse_metrics(self):
        m = night.parse_metrics("s", self.LINES)
        self.assertEqual(m["s: w3c EL (pellet-rs)"], dict(**{"pass": 66, "fail": 0, "known": 0, "unexpected": 0, "skip": 17}))
        self.assertEqual(m["s: pellet-rs"]["known"], 5)
        self.assertEqual(m["s: "]["same"], 170)  # unlabelled: one such line per stage in practice
        self.assertEqual(m["s: "]["cls_budget"], 5)
        self.assertEqual(m["s: merge 12"], {"n": 2000, "differ": 3})
        self.assertEqual(night.parse_metrics("bioportal", self.LINES[3:4])["bioportal: "],
                         {"agree": 126, "known": 5, "disagree": 0, "timeout": 0})

    def test_check_metrics(self):
        base = night.parse_metrics("conformance", self.LINES)
        self.assertEqual(night.check_metrics(base, {})[0][2], [])
        drop = {"conformance: pellet-rs": {"pass": 171, "fail": 1, "known": 5, "unexpected": 0, "skip": 54}}
        reg = night.check_metrics(drop, {})[0][2]
        self.assertTrue(any(t.startswith("pass 172 -> 171") for t in reg) and any(t.startswith("fail") for t in reg))
        up = {"conformance: pellet-rs": {"pass": 173, "fail": 0, "known": 5, "unexpected": 0, "skip": 53}}
        _, _, reg, notes = night.check_metrics(up, {})[0]
        self.assertEqual(reg, [])  # more passes and fewer skips are changes, not regressions
        self.assertEqual(len(notes), 2)
        prev = {"w3c: extra": {"pass": 10, "fail": 0, "skip": 3}}
        now = {"w3c: extra": {"pass": 9, "fail": 0, "known": 0, "unexpected": 0, "skip": 4}}
        self.assertEqual(len(night.check_metrics(now, prev)[0][2]), 1)

    def test_java_line_and_table(self):
        line = "bench/GO\tok\t100\t200\t12300\t12600\t15\n"
        self.assertEqual(night.parse_java_line("noise\n" + line), ("ok", "jvm_total_s=12.60 classify_s=12.30"))
        self.assertEqual(night.parse_java_line("bench/GO\ttimeout\t-\t-\t-\t-\t900\n"), ("timeout", ""))
        self.assertEqual(night.parse_java_line("")[0][:5], "error")
        rows = [dict(job="bench/GO [asc]", tool="pellet-rs", status="ok", wall_s="25.2", checksum="a", note=""),
                dict(job="bench/GO", tool="pellet-java", status="ok", wall_s="15", checksum="-",
                     note="jvm_total_s=12.60 classify_s=12.30")]
        table = night.java_table(rows)
        self.assertIn("| bench/GO [asc] | ok 25.2 | ok 12.60 (classify 12.30) | 2.00 |", table)
        self.assertEqual(night.java_table(rows[:1]), [])

    def test_operand_orders(self):
        self.assertEqual(night.with_order("bench/GO", "asc"), "bench/GO [asc]")
        self.assertEqual(night.base_job("bench/GO [asc]"), "bench/GO")
        r = lambda job, cs: dict(job=job, tool="pellet-rs", status="ok", checksum=cs)
        self.assertEqual(night.order_disagreements([r("bench/GO [desc]", "a"), r("bench/GO [asc]", "a")]), [])
        self.assertEqual(night.order_disagreements([r("bench/GO [desc]", "a"), r("bench/GO [asc]", "b")]),
                         [("bench/GO", {"bench/GO [desc]": "a", "bench/GO [asc]": "b"})])

    def test_bench_job_order_and_java(self):
        entries = {"bench/GO": {"id": "bench/GO", "path": "bench-corpus/GO.ofn"}}
        j = night.bench_job(entries, set(), "bench/GO", "pellet-rs", "bench", 60, order="asc")
        self.assertEqual(j.name, "bench/GO [asc]")
        if not j.skip:
            self.assertEqual(j.argv[-2:], ["--operand-order", "asc"])
        self.assertEqual(night.bench_job(entries, set(), "bench/GO", "pellet-rs", "bench", 60).name, "bench/GO")
        jj = night.bench_job(entries, set(), "bench/GO", "pellet-java", "bench", 900)
        self.assertEqual((jj.tool, jj.argv[-1], jj.env["TIMEOUT"]), ("pellet-java", "bench/GO", "840"))

    def test_whelk_conversion_and_compare_jobs(self):
        import tempfile
        from unittest import mock
        with tempfile.TemporaryDirectory() as data:
            os.makedirs(os.path.join(data, "bench-corpus"))
            open(os.path.join(data, "bench-corpus/GO.ofn"), "w").close()
            entries = {"bench/GO": {"id": "bench/GO", "path": "bench-corpus/GO.ofn"}}
            bins = {t: os.devnull for t in night.rb.BINS}
            with mock.patch.object(night.rb, "DATA", data), mock.patch.dict(night.rb.BINS, bins), \
                    mock.patch.object(night.shutil, "which", lambda _: "/bin/robot"):
                job = lambda: night.bench_job(entries, set(), "bench/GO", "whelk-rs", "bench", 60)
                target = os.path.join(data, "bench-corpus/owl/GO.owl")
                jobs = night.with_conversions([job(), job()])
                self.assertEqual([j.tool for j in jobs], ["robot", "whelk-rs", "whelk-rs"])
                self.assertEqual(jobs[0].argv[-1], target)
                self.assertIn(target, jobs[1].argv)
                self.assertTrue(jobs[1].discard_stdout and not jobs[1].hash_stdout)
                os.makedirs(os.path.dirname(target))
                open(target, "w").close()
                self.assertEqual([j.tool for j in night.with_conversions([job()])], ["whelk-rs"])
                c = night.bench_job(entries, set(), "bench/GO", "compare", "queue", 60, rundir=data)
                self.assertEqual((c.tool, c.gate, c.mem_gb, c.env["ELK_XMX"], c.skip), ("compare", False, 10, "8g", None))
                self.assertIn("--reference", c.argv)
        m = night.parse_metrics("compare", ["  pellet-rs  DIFF (3)", "compare GO.ofn pellet-rs: 1 missing, 2 extra"])
        self.assertEqual(m, {"compare: GO.ofn pellet-rs": {"missing": 1, "extra": 2}})

    def test_history_summary(self):
        import history_summary as hs
        row = lambda d, w, cs="a", st="ok": dict(date=d, rev="r", tool="pellet-rs", job="bench/GO", status=st,
                                                  wall_s=str(w), checksum=cs)
        flags = lambda rows: hs.summarise(rows)[0]["flags"]
        base = [row("d1", 100), row("d2", 102), row("d3", 98)]
        self.assertEqual(flags(base + [row("d4", 101)]), [])
        self.assertEqual(flags(base + [row("d4", 160)]), ["SLOWER"])
        self.assertEqual(flags(base + [row("d4", 50)]), ["FASTER"])
        self.assertEqual(flags(base + [row("d4", 101, "b")]), ["CHANGED"])
        self.assertEqual(flags(base + [row("d4", 900, "-", "timeout")]), ["FAILING"])
        self.assertEqual(flags([row("d1", 3), row("d2", 4), row("d3", 8)]), [])  # under the 5 s floor
        self.assertEqual(hs.sparkline([1, 1]), "▁▁")
        self.assertEqual(hs.sparkline([0, 10]), "▁█")
        self.assertEqual(hs.summarise([row("d1", 5, st="skipped")]), [])

    def test_overnight_plan(self):
        class A: pass
        a = A()
        a.budgets, a.rundir, a.roundtrip_cmd, a.roundtrip_timeout = {}, "/x", "", 60
        a.w3c_timeout = a.bioportal_timeout = a.w3c_extra_timeout = 10
        a.conformance_timeout, a.w3c_extra, a.with_big, a.random = 60, False, False, False
        a.random_specs = night.RANDOM_DEFAULT
        a.queue, a.job_timeout, a.dir = os.devnull, 900, "/x"
        a.roundtrip_classify, a.roundtrip_classify_budget = "ofn,owx", 99
        names = [n for n, _, _ in night.overnight_stages(a, {}, set())]
        self.assertEqual(names, ["conformance", "w3c", "roundtrip", "bioportal", "queue"])
        rt = [j for n, _, js in night.overnight_stages(a, {}, set()) if n == "roundtrip" for j in js][0]
        self.assertEqual(rt.env["ROUNDTRIP_CLASSIFY"], "ofn,owx")
        self.assertEqual(rt.env["ROUNDTRIP_CLASSIFY_BUDGET_SECS"], "99")
        a.w3c_extra = True
        stages = night.overnight_stages(a, {}, set())
        self.assertEqual(stages[-1][0], "w3c-extra")
        self.assertFalse(stages[-1][2][0].gate)
        a.random = True
        stages = night.overnight_stages(a, {}, set())
        self.assertEqual(stages[-1][0], "random")
        job = stages[-1][2][0]
        self.assertFalse(job.gate)
        self.assertEqual(job.argv[4:6], ["merge:8:2000", "merge:12:2000"])
        self.assertEqual(job.argv[-2:], ["finkey:8:1000", "pigkey:8:1000"])

    def test_default_budgets_fit_the_deadline(self):
        for profile, budgets in night.BUDGETS.items():
            self.assertLessEqual(sum(budgets.values()), night.DEADLINE_MIN[profile] - night.BUILD_RESERVE_MIN)

    def test_queue_in_both_profiles(self):
        import tempfile
        class A: pass
        a = A()
        a.rundir, a.job_timeout = "/x", 900
        with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
            f.write("bench/GO timeout=1800 # long\nbench/GO\n")
            f.flush()
            a.queue = f.name
            entries = {"bench/GO": {"id": "bench/GO", "path": "bench-corpus/GO.ofn"}}
            jobs = night.queue_jobs(a, entries, set(), 60)
            self.assertEqual([j.min_s for j in jobs], [1800, 900])
            self.assertEqual([j.min_s for j in night.queue_jobs(a, entries, set(), 10)], [540, 540])
            self.assertEqual([j.min_s for j in night.queue_jobs(a, entries, set(), 0)], [0, 0])
            a.budgets, a.tools, a.ids, a.dir = {"queue": 7}, [], [], "/x"
            a.compare_timeout, a.mem = 60, None
            name, budget, jobs = night.nightly_stages(a, entries, set())[0]
            self.assertEqual((name, budget, len(jobs)), ("queue", 7, 2))

    def test_only_jobs_that_ran_leave_the_queue(self):
        import argparse, contextlib, io, tempfile
        from unittest import mock
        def plan(args, entries, with_imports):
            jobs = [night.Job(n, "pellet-rs", "queue", ["true"], min_s=s) for n, s in (("long", 600), ("short", 0))]
            for j in jobs:
                j.queue_line = j.name
            return [("queue", 5, jobs)]
        ran = dict(status="ok", wall=1, user=1, rss=1, checksum="-", out=None, err="x")
        with tempfile.TemporaryDirectory() as d:
            queue = os.path.join(d, "queue.txt")
            with open(queue, "w") as f:
                f.write("long\nshort\n")
            args = argparse.Namespace(dir=d, queue=queue, profile="p", dry_run=False, wait_backup=0, build=False,
                                      min_free_gb=0, max_load=1, deadline_min=60, min_job_s=30, queue_consume=True)
            with mock.patch.dict(night.PROFILES, {"p": plan}), mock.patch.object(night, "run_job", lambda *_: ran), \
                    mock.patch.object(night, "busy_reason", lambda *_: None), \
                    mock.patch.object(night, "git_rev", lambda: "r"), \
                    mock.patch.object(night.subprocess, "run", lambda *a, **k: argparse.Namespace(returncode=0)), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(night.execute(args), 0)
            with open(queue) as f:
                self.assertEqual(f.read(), "long\n")
            with open(os.path.join(d, "queue-done.tsv")) as f:
                self.assertEqual([l.split("\t")[1] for l in f], ["short"])

    def test_repeated_job_keeps_both_outputs(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            job = night.Job("bench/GO", "pellet-rs", "queue", ["true"])
            first, second = (night.run_job(job, 10, d, systemd=False) for _ in range(2))
            self.assertNotEqual(first["err"], second["err"])

    def test_peak_memory_of_a_job(self):
        import subprocess, tempfile
        from unittest import mock
        if subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"]).returncode != 0:
            self.skipTest("no systemd user scopes")
        hold = "import time; b = bytearray(200 << 20); time.sleep({})"
        with tempfile.TemporaryDirectory() as d:
            def run(name, code, timeout=20, **kw):
                job = night.Job(name, "pellet-rs", "s", [sys.executable, "-I", "-c", code], mem_gb=1, **kw)
                return night.run_job(job, timeout, d)
            ok, late = run("ok", hold.format(0)), run("late", hold.format(30), timeout=2)
            self.assertEqual((ok["status"], ok["cgroup"]), ("ok", False))
            self.assertEqual((late["status"], late["cgroup"]), ("timeout", True))
            oom = run("oom", "b = bytearray(2 << 30)")
            self.assertEqual((oom["status"], oom["cgroup"]), ("killed(oom?)", True))
            for res, low, high in ((ok, 200, 300), (late, 200, 300), (oom, 900, 1025)):
                self.assertTrue(low < res["rss"] < high, res)
            # killed before any poll saw it: systemd's kept peak still counts, there is no user time
            with mock.patch.object(night, "cgroup_usage", lambda *a: None):
                unseen = run("unseen", "b = bytearray(2 << 30)")
            self.assertEqual((unseen["status"], unseen["cgroup"], unseen["user"]), ("killed(oom?)", True, None))
            self.assertTrue(900 < unseen["rss"] < 1025, unseen)
            # no cgroup to ask: the figures are absent, not the runner's own
            job = night.Job("bare", "pellet-rs", "s", ["sleep", "30"])
            bare = night.run_job(job, 0.2, d, systemd=False)
            self.assertEqual((bare["rss"], bare["user"], night.figure(bare["rss"], 0)), (None, None, "-"))

    def test_size_of_a_zipped_download_is_of_what_is_inside(self):
        import gzip, io, tempfile, zipfile
        import select_chain_dr as sel
        packed = io.BytesIO()
        with zipfile.ZipFile(packed, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr("a.owl", b" " * (3 << 20))
            z.writestr("b.owl", b"rdfs:range" + b" " * (1 << 20))
        with tempfile.TemporaryDirectory() as d:
            for name, data, mb in (("zipped", packed.getvalue(), 4), ("plain", b" " * (2 << 20), 2)):
                path = os.path.join(d, name + ".gz")
                with gzip.open(path, "wb") as f:
                    f.write(data)
                self.assertAlmostEqual(sel.uncompressed_mb(path), mb, places=3)
            self.assertEqual(sel.scan(os.path.join(d, "zipped.gz"))["range"], 1)

    def test_heavy_w3c_cases_run_last(self):
        from unittest import mock
        class A: pass
        a = A()
        a.w3c_extra_timeout = 7
        heavy = next(iter(night.W3C_EXTRA_HEAVY))
        with mock.patch.object(night, "w3c_manifest", lambda: "m"), \
                mock.patch.object(night, "w3c_extra_cases", lambda _: [(heavy, "null"), ("b", "null")]):
            self.assertEqual([j.name for j in night.w3c_extra_stage(a)], ["w3c-extra/b", f"w3c-extra/{heavy}"])

    def test_heavy_w3c_cases_rotate(self):
        from unittest import mock
        class A: pass
        a = A()
        a.w3c_extra_timeout = 7
        one, two, three = list(night.W3C_EXTRA_HEAVY)[:3]
        ran = lambda i, d, status="error(101)": dict(job=f"w3c-extra/{i}", tool="cargo", date=d, status=status)
        history = [ran(one, "d1"), ran(two, "d1"), ran(three, "d0"), ran(three, "d2", "skipped")]
        with mock.patch.object(night, "w3c_manifest", lambda: "m"), \
                mock.patch.object(night, "w3c_extra_cases", lambda _: [(i, "null") for i in (one, two, "b", three)]):
            jobs = night.w3c_extra_stage(a, history)
        self.assertEqual([j.name for j in jobs], [f"w3c-extra/{i}" for i in ("b", three, one, two)])
        self.assertEqual([(j.min_s, j.metrics) for j in jobs[:2]], [(0, None), (660, f"w3c-extra/{three}")])

    def test_unused_budget_passes_on(self):
        import argparse, contextlib, io, tempfile
        from unittest import mock
        clock, limits = [1000.0], []
        def plan(args, entries, with_imports):
            job = lambda name: night.Job(name, "pellet-rs", "s", [name], timeout=10000)
            return [("a", 10, [job("60")]), ("off", 0, [job("1")]), ("b", 5, [job("1000")]),
                    ("c", 2, [job("100")]), ("d", 1, [job("1")])]
        def run(job, timeout, rundir):
            limits.append((job.name, timeout))
            clock[0] += min(float(job.argv[0]), timeout)
            return dict(status="ok", wall=1, user=1, rss=1, checksum="-", out=None, err="x")
        with tempfile.TemporaryDirectory() as d:
            args = argparse.Namespace(dir=d, queue=os.devnull, profile="p", dry_run=False, wait_backup=0, build=False,
                                      min_free_gb=0, max_load=1, deadline_min=19, min_job_s=30, queue_consume=True)
            with mock.patch.dict(night.PROFILES, {"p": plan}), mock.patch.object(night, "run_job", run), \
                    mock.patch.object(night.time, "time", lambda: clock[0]), \
                    mock.patch.object(night, "busy_reason", lambda *_: None), \
                    mock.patch.object(night, "git_rev", lambda: "r"), \
                    mock.patch.object(night.subprocess, "run", lambda *a, **k: argparse.Namespace(returncode=0)), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(night.execute(args), 0)
            report, = os.listdir(os.path.join(d, "reports"))
            with open(os.path.join(d, "reports", report)) as f:
                text = f.read()
        # a leaves 540 s: nothing for the stage with no budget, all of it on top of b's 300; b uses all
        # that, so c has its own 120 s only, and d what c left (20 s) on top of its 60 s.
        self.assertEqual(limits, [("60", 600), ("1000", 840), ("100", 120), ("1", 80)])
        self.assertIn("| b | 5 | 9.0 | 14.0 | 1 |", text)

    def test_default_baselines_expect_gos_extras_and_nothing_missing(self):
        key = "compare: GO.ofn pellet-rs"
        counts = lambda m, e: {key: {"missing": m, "extra": e}}
        verdict = lambda m, e, previous={}: night.check_metrics(counts(m, e), previous)[0][2]
        self.assertEqual(verdict(0, 14), [])
        self.assertEqual(verdict(0, 14, counts(0, 14)), [])
        # one entailment lost and one extra less, or one more: neither hides in a total
        self.assertEqual(verdict(1, 13), ["missing 0 -> 1 vs baseline", "extra 14 -> 13 vs baseline"])
        self.assertEqual(verdict(0, 13), ["extra 14 -> 13 vs baseline"])
        self.assertEqual(verdict(0, 15), ["extra 14 -> 15 vs baseline"])
        # after a change of the baseline the last good run's number of extras does not count
        self.assertEqual(verdict(0, 14, counts(0, 12)), [])
        # without a baseline: missing is a failure of pellet-rs, extras are only compared with the previous run
        other = "compare: EFO.ofn pellet-rs"
        self.assertEqual(night.check_metrics({other: {"missing": 2, "extra": 5}}, {})[0][2], ["missing = 2"])
        self.assertEqual(night.check_metrics({other: {"missing": 0, "extra": 5}}, {})[0][2], [])
        self.assertEqual(night.check_metrics({other: {"missing": 0, "extra": 4}},
                                             {other: {"missing": 0, "extra": 5}})[0][2], ["extra 5 -> 4 vs previous"])

    def test_metrics_with_one_total_per_comparison_are_still_read(self):
        import json, tempfile
        old = {"compare: GO.ofn pellet-rs": {"differ": 14}, "compare: GO.ofn whelk": {"differ": 0},
               "random merge 8": {"differ": 3}, "bioportal: ": {"agree": 1}}
        with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
            json.dump(old, f)
            f.flush()
            got = night.read_metrics(f.name)
        self.assertEqual(got, {"compare: GO.ofn whelk": {"missing": 0, "extra": 0},
                               "random merge 8": {"differ": 3}, "bioportal: ": {"agree": 1}})

    def test_compare_stage_counts_and_silence(self):
        import argparse, contextlib, io, json, tempfile
        from unittest import mock
        def plan(args, entries, with_imports):
            return [("compare", 5, [night.Job("bench/GO", "compare", "compare", ["x", "/data/GO.ofn"], gate=False)])]
        def execute(d, text, status="ok"):
            out = os.path.join(d, "out")
            with open(out, "w") as f:
                f.write(text)
            ran = dict(status=status, wall=1, user=1, rss=1, checksum="-", out=out, err=os.path.join(d, "err"))
            args = argparse.Namespace(dir=d, queue=os.devnull, profile="p", dry_run=False, wait_backup=0, build=False,
                                      min_free_gb=0, max_load=1, deadline_min=60, min_job_s=30, queue_consume=True)
            with mock.patch.dict(night.PROFILES, {"p": plan}), mock.patch.object(night, "run_job", lambda *_: ran), \
                    mock.patch.object(night, "busy_reason", lambda *_: None), \
                    mock.patch.object(night, "git_rev", lambda: "r"), \
                    mock.patch.object(night.subprocess, "run", lambda *a, **k: argparse.Namespace(returncode=0)), \
                    contextlib.redirect_stdout(io.StringIO()):
                return night.execute(args)
        key = "compare: GO.ofn pellet-rs"
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "metrics.json"), "w") as f:
                json.dump({key: {"differ": 14}}, f)
            self.assertEqual(execute(d, "compare GO.ofn pellet-rs: 0 missing, 14 extra\n"), 0)
            good = {"missing": 0, "extra": 14}
            self.assertEqual(night.read_metrics(os.path.join(d, "metrics.json"))[key], good)
            for text, status in (("compare GO.ofn pellet-rs: 1 missing, 13 extra\n", "ok"),
                                 ("compare GO.ofn pellet-rs: TIMEOUT pellet-rs after 600s\n", "ok"),
                                 ("compare GO.ofn reference elk: ERROR\n", "error(2)"),
                                 ("compare GO.ofn pellet-rs: 14 differ\n", "ok"),
                                 ("", "killed(oom?)")):
                self.assertEqual(execute(d, text, status), 1, text)
                self.assertEqual(night.read_metrics(os.path.join(d, "metrics.json"))[key], good)

    def test_chain_dr_jobs(self):
        import tempfile
        from unittest import mock
        class A: pass
        a = A()
        a.chain_dr_timeout, a.chain_dr_ids = 100, "CARO,ENVO"
        with tempfile.TemporaryDirectory() as data, mock.patch.object(night.rb, "DATA", data), \
                mock.patch.dict(night.rb.BINS, {"pellet-rs": os.devnull}), \
                mock.patch.object(night.os.path, "exists", lambda p: not p.endswith(".ofn")), \
                mock.patch.object(night.shutil, "which", lambda _: "/bin/robot"):
            # CARO and ENVO are in the file; the one run longest ago (here never) comes first.
            history = [dict(job="chain-dr/CARO", tool="pellet-rs", status="ok", date="d1")]
            jobs = night.chain_dr_jobs(a, history)
        self.assertEqual([(j.tool, j.name) for j in jobs[:3]],
                         [("robot", "chain-dr/ENVO"), ("pellet-rs", "chain-dr/ENVO"),
                          ("pellet-rs", "chain-dr/ENVO-no-implied")])
        self.assertEqual(jobs[4].name, "chain-dr/CARO")
        _, on, off = jobs[:3]
        self.assertEqual((on.min_s, off.min_s, off.env["PELLET_NO_CHAIN_IMPLIED"]), (200, 100, "1"))
        # the conversion made nothing (its directory is gone): neither run of the pair starts
        self.assertIn("no input", on.skip_when())
        self.assertIn("no input", off.skip_when())
        with tempfile.NamedTemporaryFile("w", suffix=".err") as f, \
                mock.patch.object(night.os.path, "exists", lambda _: True):
            self.assertIsNone(on.skip_when())
            self.assertIn("did not run", off.skip_when())  # the run with chain_implied was skipped
            on.result = dict(status="ok", err=f.name)
            self.assertIn("tableau not used", off.skip_when())
            f.write("chain-implied axioms: 3\n")
            f.flush()
            self.assertIsNone(off.skip_when())
            f.write("chain-implied axioms: 0\n")
            f.flush()
            self.assertIn("no chain-implied", off.skip_when())
        row = lambda job, wall, cs, note="": dict(stage="chain-dr", tool="pellet-rs", job=job, status="ok",
                                                   wall_s=wall, checksum=cs, note=note)
        table = night.chain_dr_table([row("chain-dr/X", "9", "a", "1 MB implied=3"),
                                      row("chain-dr/X-no-implied", "4", "b")])
        self.assertEqual(table[-1], "| chain-dr/X | 3 | ok 9 | ok 4 | DIFFER |")
        self.assertEqual(night.order_disagreements(
            [row("chain-dr/X", "9", "a"), row("chain-dr/X-no-implied", "4", "b")]), [])

    def test_chain_dr_leaves_out_unusable_inputs_unless_named(self):
        class A: pass
        a = A()
        a.chain_dr_timeout, a.chain_dr_ids = 100, ""
        jobs = night.chain_dr_jobs(a, [])
        dinto = [j for j in jobs if j.name.startswith("chain-dr/DINTO")]
        self.assertEqual([(j.tool, j.skip) for j in dinto],
                         [("pellet-rs", night.CHAIN_DR_UNUSABLE["DINTO"])] * 2)
        a.chain_dr_ids = "DINTO"
        self.assertNotIn(night.CHAIN_DR_UNUSABLE["DINTO"], [j.skip for j in night.chain_dr_jobs(a, [])])

    def test_oom_killed_reads_the_scope_result_and_clears_it(self):
        from unittest import mock
        for result, expected, calls in (("oom-kill\n", True, 2), ("success\n", False, 1)):
            with mock.patch.object(night.subprocess, "run", return_value=mock.Mock(stdout=result)) as run:
                self.assertEqual(night.oom_killed("x.scope"), expected)
            self.assertEqual(run.call_count, calls)

    def test_w3c_extra_is_one_process_per_case(self):
        import tempfile
        rows = ["id\tkind\tstatus\tprofiles\tdir\tconcl\texport",
                "a\tconsistency\tAPPROVED\tDL\ta\t-\tok",
                "b\tconsistency\tnull\tDL,EL\tb\t-\tok",
                "c\tconsistency\tEXTRACREDIT\tDL\tc\t-\trecovered:ofn",
                "d\tconsistency\tEXTRACREDIT\tFULL\td\t-\tok",
                "e\tconsistency\tEXTRACREDIT\tDL\te\t-\tFAILED: X"]
        with tempfile.NamedTemporaryFile("w", suffix=".tsv") as f:
            f.write("\n".join(rows) + "\n")
            f.flush()
            self.assertEqual(night.w3c_extra_cases(f.name), [("b", "null"), ("c", "EXTRACREDIT")])

            class A: pass
            a = A()
            a.w3c_extra_timeout = 7
            real = night.w3c_manifest
            try:
                night.w3c_manifest = lambda: f.name
                jobs = night.w3c_extra_stage(a)
                self.assertEqual([j.name for j in jobs], ["w3c-extra/b", "w3c-extra/c"])
                self.assertEqual(jobs[1].env["W3C_ONLY"], "c")
                self.assertEqual(jobs[1].env["W3C_ALSO_STATUS"], "EXTRACREDIT")
                self.assertEqual((jobs[0].timeout, jobs[0].gate), (67, False))
                night.w3c_manifest = lambda: None
                self.assertTrue(night.w3c_extra_stage(a)[0].skip)
            finally:
                night.w3c_manifest = real
        found = {}
        night.add_metrics(found, {"s: x": {"pass": 1, "fail": 0}})
        night.add_metrics(found, {"s: x": {"pass": 2, "fail": 1}})
        self.assertEqual(found, {"s: x": {"pass": 3, "fail": 1}})


if __name__ == "__main__":
    unittest.main()
