#!/usr/bin/env python3
"""Unit tests for bench/night.py's pure parts: python3 bench/test_night.py"""
import os, sys, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import night


class NightTests(unittest.TestCase):
    def test_queue_line(self):
        self.assertEqual(night.parse_queue_line('bench/GO tool=rustdl extra="--no-caches" # TASK-9'),
                         ("bench/GO", {"tool": "rustdl", "extra": "--no-caches"}, "TASK-9"))
        self.assertIsNone(night.parse_queue_line("  # only a comment"))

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
             "roundtrip: 226 documents: same 170 | known 14 | DIFFER 0 | FAILED 0 | skipped 42 | unexpected-same 0"]

    def test_parse_metrics(self):
        m = night.parse_metrics("s", self.LINES)
        self.assertEqual(m["s: w3c EL (pellet-rs)"], dict(**{"pass": 66, "fail": 0, "known": 0, "unexpected": 0, "skip": 17}))
        self.assertEqual(m["s: pellet-rs"]["known"], 5)
        self.assertEqual(m["s: "]["same"], 170)  # unlabelled: one such line per stage in practice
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

    def test_overnight_plan(self):
        class A: pass
        a = A()
        a.budgets, a.rundir, a.roundtrip_cmd, a.roundtrip_timeout = {}, "/x", "", 60
        a.w3c_timeout = a.bioportal_timeout = a.w3c_extra_timeout = 10
        a.conformance_timeout, a.w3c_extra, a.with_big = 60, False, False
        names = [n for n, _, _ in night.overnight_stages(a, {}, set())]
        self.assertEqual(names, ["conformance", "w3c", "roundtrip", "bioportal"])
        a.w3c_extra = True
        stages = night.overnight_stages(a, {}, set())
        self.assertEqual(stages[-1][0], "w3c-extra")
        self.assertFalse(stages[-1][2][0].gate)


if __name__ == "__main__":
    unittest.main()
