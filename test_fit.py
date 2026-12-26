from math import pi, tau
import unittest

from doors import place, sample, valid_runs
from fit import experiment
from strip import Strip
from thickness import arcs, has_jump, moments, profile, value


class ThicknessTests(unittest.TestCase):
    def test_angular_integrals(self):
        for n in (1, 3, 4, 5, 8, 11):
            for word, rooms in valid_runs(n):
                strip = Strip(rooms)
                area = 0
                for lo, hi, ab in arcs(profile(strip)):
                    integral, first, square = moments(ab, lo, hi)
                    area += integral
                    self.assertTrue(0 <= square <= integral + 1e-12, word)
                    self.assertTrue(0 <= first <= integral * (hi-lo) + 1e-12, word)
                self.assertAlmostEqual(area / tau, n / strip.disk_area, places=12, msg=word)

    def test_one_square(self):
        p = profile(Strip(place("L")))
        self.assertFalse(has_jump(p))
        self.assertAlmostEqual(value(p[0][1], 0), 0.5)
        self.assertAlmostEqual(value(p[0][1], pi/4), 1)
        share, *_ = experiment(p)
        # One octant has f = sec²(theta)/2, giving mean square 4/(3 pi).
        self.assertAlmostEqual(share.rms**2, 4/(3*pi) - (2/pi)**2)

    def test_periodic_fit(self):
        strip = Strip(sample(32, 42)[1])
        share, coarse, corrected, fine = experiment(profile(strip))
        self.assertAlmostEqual(share.lines[0][0], 32 / strip.disk_area)
        for result, expected in zip((share, coarse, corrected, fine),
                                    (0.240642, 0.131105, 0.111299, 0.080568)):
            self.assertAlmostEqual(result.rms, expected, delta=1e-6)
            self.assertAlmostEqual(sum(a+b for a,b in result.lines) / (2*len(result.lines)),
                                   32 / strip.disk_area)
        for result in (coarse, fine):
            for i, (left, _) in enumerate(result.lines):
                self.assertEqual(left, result.lines[i-1][1])
        for i, (a, b) in enumerate(corrected.lines):
            x, y = coarse.lines[i]
            self.assertAlmostEqual(b-a, y-x)
            self.assertAlmostEqual(coarse.losses[i] - corrected.losses[i], (a-x)**2)
