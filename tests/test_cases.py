"""Check portable examples against the Python implementation."""

import json
from math import degrees
from pathlib import Path
import unittest

from python.doors_core.fit import experiment
from python.doors_core.solid import inner_radius2, solid_plan
from python.doors_core.strip import Strip
from python.doors_core.thickness import closed_axis, has_jump, profile
from python.doors_core.walk import place
from python.doors_core.weave import at_length
from python.doors_core.worst import measure

CASES = json.loads(Path(__file__).with_name("cases.json").read_text(encoding="utf-8"))


class ReferenceTests(unittest.TestCase):
    def test_walks(self):
        for word in CASES["blocked"]:
            self.assertIsNone(place(word), word)
        for case in CASES["walks"]:
            with self.subTest(word=case["doors"]):
                rooms = place(case["doors"])
                if "rooms" in case:
                    self.assertEqual(list(map(list, rooms)), case["rooms"])
                strip = Strip(rooms)
                self.assertEqual(list(map(str, strip.center)), case["center"])
                self.assertEqual(str(4*strip.r2), case["diameter_squared"])
                self.assertEqual(str(strip.before), case["before"])
                self.assertEqual(str(strip.between), case["between"])
                if "east_limits" in case:
                    rules = profile(strip)
                    self.assertFalse(has_jump(rules))
                    limits = [str(rules[i][1][0]) for i in (-1, 0)]
                    self.assertEqual(limits, case["east_limits"])
                    east, west = closed_axis(rooms, strip.center, strip.r2, axis=0)
                    self.assertEqual(str(east), case["closed_east"])
                    self.assertEqual(west, east)
                if "rms_8" in case:
                    fits = experiment(profile(strip), 8)
                    self.assertEqual(len(fits), len(case["rms_8"]))
                    for fit, rms in zip(fits, case["rms_8"]):
                        self.assertAlmostEqual(fit.rms, rms, delta=1e-9)

    def test_solid(self):
        for case in CASES["solid"]:
            n = case["rooms"]
            with self.subTest(rooms=n):
                rooms, r2 = solid_plan(n).build()
                self.assertEqual(len(rooms), n)
                self.assertEqual(str(4*r2), case["diameter_squared"])
                self.assertEqual(str(inner_radius2(rooms)), case["inner_radius_squared"])

    def test_mitchell(self):
        for case in CASES["mitchell"]:
            with self.subTest(case=case):
                rooms, r2 = at_length(case["rooms"], uniform=case["uniform"],
                                      neighbors=case.get("neighbors", False))
                self.assertEqual(len(rooms), case["rooms"])
                self.assertEqual(str(4*r2), case["diameter_squared"])
                _, peaks = measure(rooms, r2)
                actual, direction = max(peaks)
                self.assertAlmostEqual(actual, case["worst"], delta=2e-6)
                self.assertAlmostEqual(degrees(direction), case["degrees"], delta=.001)
