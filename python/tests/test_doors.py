from math import pi, sqrt
import unittest

from ..doors_core.walk import measure, place, sample, valid_runs


class RunTests(unittest.TestCase):
    def test_blocked_squares(self):
        self.assertIsNone(place("LLL"))    # Exit equals entrance.
        self.assertIsNone(place("LLLR"))   # Room on entrance.
        self.assertIsNone(place("LRRR"))   # Exit on room 1.
        self.assertIsNone(place("LRRRL"))  # Room on room 1.
        self.assertEqual(place("LRRL"), [(0, 0), (-1, 0), (-1, 1), (0, 1)])

    def test_one_room(self):
        d, share = measure(place("L"))
        self.assertAlmostEqual(d, sqrt(2))
        self.assertAlmostEqual(share, 2 / pi)

    def test_three_boundary_corners(self):
        # The corners (-0.5, -1.5), (0.5, -0.5), (-3.5, 2.5) form
        # an acute triangle with circumcenter (-12/7, 5/7).
        d, _ = measure(place("LLRRLRRLLR"))
        self.assertAlmostEqual(d, 25 * sqrt(2) / 7)

    def test_reject_whole_run(self):
        # Seed 14 draws LRRR (blocked exit), then LLRR.
        self.assertEqual(sample(4, 14), ("LLRR", place("LLRR")))

    def test_all_sequences(self):
        for n, valid, smallest, largest in [
            (3, 6, 2.83, 2.83),
            (4, 10, 2.83, 3.61),
            (5, 16, 3.61, 4.24),
            (8, 68, 4.47, 6.40),
            (11, 282, 4.47, 8.49),
        ]:
            with self.subTest(n=n):
                diameters = [measure(rooms)[0] for _, rooms in valid_runs(n)]
                self.assertEqual(len(diameters), valid)
                self.assertEqual(round(min(diameters), 2), smallest)
                self.assertEqual(round(max(diameters), 2), largest)
