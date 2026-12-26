"""Read the two offline pages as data. Use only the Python witness."""

from fractions import Fraction as F
from itertools import product
import json
from math import ceil, floor
from pathlib import Path
import unittest

from python.doors_core.reversal import history
from python.doors_core.walk import corners, squared_distance
from python.doors_core.weave import counts, layout, weave


def data(name):
    path = Path(__file__).resolve().parents[1] / "docs" / "figures" / (name + ".html")
    return json.loads(path.read_text().split('id="data">')[1].split("</script>")[0])


class Instruments(unittest.TestCase):
    def test_memory(self):
        frames = data("memory")
        for n, rows in enumerate(frames, 1):
            self.assertEqual(len(rows), 44*n + 30)
            for j in range(n):
                self.assertEqual(rows[29+28*j][2], 8)
                self.assertEqual(rows[41+28*j][2], 0)
                if n > 1:
                    following = 5 if j == n-1 else 4
                    self.assertGreater(rows[41+28*j+following][2], 0)
        for n in (1, 2):
            for word in product((0, 1), repeat=n):
                rows = frames[n-1]
                rooms = [(x, y) for x, y, *_ in rows]
                for j, b in enumerate(word):
                    for i in (40, 41):
                        k = i+28*j
                        rooms[k] = rooms[k][0], 2-2*b
                for k, (center, r2) in enumerate(history(rooms)):
                    _, _, m, x, y, r, d, *points = rows[k]
                    self.assertEqual((center, r2), ((F(x, d), F(y, d)), F(r, d)))
                    for a, b in zip(points[::2], points[1::2]):
                        self.assertEqual(squared_distance((F(a, 2), F(b, 2)), center), r2)
                    eligible = all(u.denominator == 1 for u in center) and r2.denominator == 2
                    retry = 0 if eligible else -1
                    if eligible and k:
                        for i, c in enumerate(sorted(corners([rooms[k]]))):
                            if squared_distance(c, center) == r2:
                                retry |= 1 << i
                    if k in (41, 69) and (k-41)//28 < n:
                        m = 4*word[(k-41)//28]
                    self.assertEqual(retry, m)

    def test_slab_references(self):
        field = data("microscope")
        for col in field["cols"]:
            b = col["b"]
            r2, rows = layout(b)
            self.assertEqual(int(4*r2), col["r4"])
            self.assertEqual(counts(b, rows)[0], col["low"])
            self.assertEqual([list(r) for r in rows], col["rows"])
            scores = [F(u*u, u*u+v*v) - (u*u+v*v)/r2
                      for j, left, right in rows for x in range(left, right, 4)
                      for u, v in [(x+2, j*b+(b-1)//2)]]
            free, fixed = col["targets"][2]
            self.assertEqual(free["tall"], [i+1 for i, s in enumerate(scores) if s >= 0])
            order = sorted(range(len(scores)), key=scores.__getitem__, reverse=True)
            self.assertEqual(fixed["tall"], sorted(i+1 for i in order[:len(order)//2]))

    def test_threshold(self):
        field = data("microscope")
        col = field["cols"][0]
        ref = col["targets"][1][0]
        t = F(52, 11833)
        g = t - F(1, 2**80)
        self.assertEqual(len(weave(7, lambda _: float(g))[0]), 2024)
        self.assertEqual((col["low"], ref["tall"]), (1992, []))
        for direction, f in enumerate((round, floor, ceil)):
            def distinct(p):
                return f(g * 2**(p+7)) != f(t * 2**(p+7))
            self.assertEqual([p for p in range(2, 73) if distinct(p)],
                             [71] if direction == 0 else [72])
            for p, changes in zip(field["bits"], ref["runs"][direction]):
                self.assertEqual(changes[0] if changes else [], [] if distinct(p) else [127, 128])
