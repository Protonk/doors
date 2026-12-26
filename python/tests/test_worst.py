import unittest
from math import pi, tau

from ..doors_core.targets import mitchell
from ..doors_core.weave import weave
from ..doors_core.worst import PEAK, axis_error, measure, peak_error


class WorstTests(unittest.TestCase):
    def test_empty_sector_includes_target_peak(self):
        self.assertEqual(peak_error([(0, tau, (0, 0))]), (1, PEAK))

    def test_one_sided_jump(self):
        # Use nonsingular pieces ending at a common ray.
        pieces = [(0, pi/4, (0, 0)), (pi/4, pi/2, (0, .5))]
        error, _ = peak_error(pieces)
        self.assertAlmostEqual(error, mitchell(.125), places=5)

    def test_closed_vertical_ray(self):
        # The first row is shared, the other two lie on opposite sides.
        rooms = [(-1, 0), (0, 0), (-1, 1), (0, 2)]
        north, south = axis_error(rooms, 10)
        self.assertEqual(north, (abs(.625 - mitchell(.25)), pi/2))
        self.assertEqual(south, (abs(.025 - mitchell(.75)), 3*pi/2))

    def test_off_axis_peak(self):
        east, peaks = measure(*weave(7))
        self.assertLess(east, .5)
        self.assertAlmostEqual(max(peaks)[0], .915931, delta=2e-6)
        east, peaks = measure(*weave(7, uniform=True))
        self.assertEqual(east, 0)
        self.assertAlmostEqual(max(peaks)[0], .630648, delta=2e-6)
