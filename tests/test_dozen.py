"""Verify the Julia animation data independently with the Python geometry."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import unittest

from python.doors_core.reversal import decisions, history, path, summarize


def shape(rooms):
    """Identify silhouettes even after translation, reflection or a quarter-turn."""
    variants = []
    for a, b, swap in product((-1, 1), (-1, 1), (False, True)):
        points = [(a*y, b*x) if swap else (a*x, b*y) for x, y in rooms]
        u, v = min(points)
        variants.append(sorted((x-u, y-v) for x, y in points))
    return tuple(min(variants))


def unpack(record):
    x, y, r2, den = record
    return (Fraction(x, den), Fraction(y, den)), Fraction(r2, den)


class DozenTests(unittest.TestCase):
    def test_all_arrivals(self):
        page = Path(__file__).resolve().parents[1] / "docs/figures/dozen.html"
        data = page.read_text(encoding="utf-8").split('id="walks">', 1)[1]
        walks = json.loads(data.split("</script>", 1)[0])
        self.assertEqual(len(walks), 12)
        shapes, schedules = set(), set()
        for walk in walks:
            points = path(walk["word"])
            self.assertEqual(points[:2], [(0, -1), (0, 0)])
            self.assertEqual(points[-2:], [(0, 2), (-1, 2)])
            self.assertEqual(points[1:-1], list(map(tuple, walk["rooms"])))
            self.assertEqual(len(points)-2, 61)
            shapes.add(shape(points[1:-1]))
            for direction, route in (("outward", points), ("inward", points[::-1])):
                with self.subTest(walk=walk["name"], direction=direction):
                    reports = history(route[1:-1])
                    stored = walk[direction]
                    self.assertEqual(tuple(map(unpack, stored["disks"])), reports)
                    self.assertEqual(reports[-1], ((0, 0), Fraction(125, 2)))
                    forced = [k for k, turn in enumerate(decisions(route), 1)
                              if turn == "compulsion"]
                    self.assertEqual(stored["forced"], forced)
                    self.assertEqual(len(forced), 12)
                    revisions = summarize(reports).revisions
                    self.assertEqual(tuple(stored["revisions"]), revisions)
                    self.assertEqual(len(revisions), 24)
                    schedules.add(revisions)
                    early = [i for i, (center, _) in enumerate(reports, 1)
                             if center == (0, 0) and i < revisions[-1]]
                    self.assertEqual(early, [1] if direction == "outward" else [])
        self.assertEqual(len(shapes), 12)
        self.assertEqual(len(schedules), 24)
