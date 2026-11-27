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


if __name__ == "__main__":
    unittest.main()
