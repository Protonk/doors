"""Independent, sample-level witness for the Unrolled opening.

The browser model works in a square grid.  This test reconstructs its block
choices with doors_core, then samples the resulting rooms directly at the
experiment's angular and squared-radius midpoints.
"""

import json
import math
import re
import unittest
from pathlib import Path

from python.doors_core.weave import layout, plan


PAGE = Path(__file__).parents[1] / "docs" / "figures" / "breath.html"
ANGLES = 2048
SAMPLES = 37440


def opening_data():
    """Read the embedded model payload without importing browser code."""
    html = PAGE.read_text()
    match = re.search(
        r'<script\b[^>]*\bid=["\']data["\'][^>]*>(.*?)</script>',
        html,
        re.DOTALL,
    )
    if not match:
        raise AssertionError('breath.html needs a JSON script with id="data"')
    return json.loads(match.group(1))


def diamond_profile(knots, angle):
    """Evaluate the model's periodic linear spline from integer knots."""
    u, v = math.cos(angle), math.sin(angle)
    d = abs(u) + abs(v)
    p = (d - u if v >= 0 else 3 * d + u) * (len(knots) / 4)
    i = math.floor(p / d)
    r = p - i * d
    return ((d - r) * knots[i % len(knots)] + r * knots[(i + 1) % len(knots)]) / (d * 256)


def sample_column(rooms, r4, column):
    """Return occupied flags for one angle column using UI coordinate rules."""
    angle = (column + 0.5) / ANGLES * math.tau
    cosine, sine = math.cos(angle), math.sin(angle)
    radius = math.sqrt(r4) / 2
    occupied = []
    for k in range(SAMPLES):
        depth = (k + 0.5) / SAMPLES
        r = radius * math.sqrt(depth)
        cell = (math.floor(r * cosine), math.floor(r * sine + 0.5))
        occupied.append(cell in rooms)
    return occupied


def longest_interior_gap(occupied):
    """Longest empty run strictly between the first and last occupied sample."""
    first, last = occupied.index(True), len(occupied) - 1 - occupied[::-1].index(True)
    longest = current = 0
    for hit in occupied[first:last + 1]:
        if hit:
            current = 0
        else:
            current += 1
            longest = max(longest, current)
    return longest


def runs_from_samples(occupied):
    """Half-open runs of occupied sample indices."""
    runs = []
    start = None
    for i, hit in enumerate(occupied):
        if hit and start is None:
            start = i
        elif not hit and start is not None:
            runs.append([start, i])
            start = None
    if start is not None:
        runs.append([start, len(occupied)])
    return runs


class BreathTests(unittest.TestCase):
    def test_opening_witness_columns(self):
        data = opening_data()
        self.assertEqual((data["b"], data["r4"], data["low"]), (7, 11833, 1992))
        self.assertEqual(data["rows"], [list(row) for row in layout(7)[1]])
        knots = data["knots"]
        self.assertEqual(len(knots), 128)
        self.assertTrue(all(isinstance(x, int) and 0 <= x <= 256 for x in knots))

        # `plan` independently builds the same ordinary (non-uniform) slabs;
        # the model's diamond spline supplies the block-center target.
        rooms, r2 = plan(
            7, lambda turns: diamond_profile(knots, turns * math.tau)
        ).build()
        self.assertEqual(r2, data["r4"] / 4)

        expected = {28: 17957, 1209: 1220, 1525: 886}
        columns = set(expected) | {0, 1, 512, 1023, 2047}
        room_set = set(rooms)
        for column in sorted(columns):
            samples = sample_column(room_set, data["r4"], column)
            self.assertEqual(
                runs_from_samples(samples), data["runs"][column],
                f"column {column} embedded runs",
            )
            if column not in expected:
                continue
            gap = expected[column]
            self.assertEqual(sum(samples), 19034, f"column {column} sounding count")
            self.assertEqual(longest_interior_gap(samples), gap, f"column {column} gap")
