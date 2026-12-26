from fractions import Fraction
from math import radians
import unittest
from xml.etree import ElementTree

from ..doors_core.search import groups
from ..doors_core.strip import Strip
from ..doors_core.walk import measure, place, sample, valid_runs
from ..examples.unroll import HEIGHT, WIDTH, curve, limits, svg


class StripTests(unittest.TestCase):
    def test_exhaustive_area(self):
        for n in (1, 2, 3, 4, 5, 8, 11):
            for word, rooms in valid_runs(n):
                with self.subTest(word=word):
                    strip = Strip(rooms)
                    self.assertEqual(strip.occupied, n)
                    self.assertAlmostEqual(strip.occupied / strip.disk_area, measure(rooms)[1])
                    self.assertGreaterEqual(strip.before, 0)
                    self.assertGreaterEqual(strip.between, 0)
                    self.assertLess(n + strip.added, strip.disk_area)
                    # Independently sum the triangles reaching the last wall.
                    filled = sum(s.area_to(s.bands[-1].outer) for s in strip.sectors if s.bands)
                    self.assertEqual(filled, n + strip.added)

    def test_equal_diameter(self):
        for n, d2, count, maximum in [(8, 20, 18, 1), (11, 40, 72, 3)]:
            runs = groups(n)[d2]
            self.assertEqual(len(runs), count)
            self.assertEqual(min(runs)[0], 0)
            self.assertEqual(max(runs)[0], maximum)

    def test_equal_added_area(self):
        for word, before, between in [
            ("LLRLLRRLRRL", 0, Fraction(1, 2)),
            ("LRRLLRLRLLR", Fraction(1, 2), 0),
        ]:
            strip = Strip(place(word))
            self.assertEqual(strip.r2 * 4, 41)
            self.assertEqual((strip.before, strip.between), (before, between))

    def test_separated_hits(self):
        _, rooms = sample(32, 42)
        strip = Strip(rooms)
        self.assertAlmostEqual(float(strip.added), 10.7681917629)
        sector, = (s for s in strip.sectors if limits(s)[0] < radians(140) < limits(s)[1])
        self.assertEqual([b.room for b in sector.bands], [12, 10, 7, 8])
        self.assertEqual([k for k, _, _ in sector.pieces()],
                         ["before", "occupied", "between", "occupied", "occupied", "occupied"])

    def test_unrolled_area(self):
        # Integrate the plotted curves on the strip, independent of triangle areas.
        for word in ("L", "LRRL", "LLRLLRRLRRL", sample(32, 42)[0]):
            rooms = place(word)
            strip = Strip(rooms)
            area = 0
            for sector in strip.sectors:
                lo, hi = limits(sector)
                angles = [lo + (hi - lo) * i / 256 for i in range(257)]
                for band in sector.bands:
                    upper = curve(band.inner, angles, strip.r2)
                    lower = curve(band.outer, angles, strip.r2)
                    points = [(x, v - u) for (x, u), (_, v) in zip(upper, lower)]
                    area += sum((b-a) * (u+v)/2 for (a, u), (b, v) in zip(points, points[1:]))
            self.assertAlmostEqual(area / (WIDTH * HEIGHT), measure(rooms)[1], delta=1e-5)
            ElementTree.fromstring(svg(rooms, strip, word))
