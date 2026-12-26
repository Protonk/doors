from fractions import Fraction
from math import pi
import unittest

from doors_core.fit import cells, score
from doors_core.targets import chords, mitchell
from doors_core.thickness import boundary_profile
from doors_core.walk import place
from doors_core.weave import at_length, counts, layout, weave, word


class WeaveTests(unittest.TestCase):
    def check_walk(self, rooms, r2):
        x0, y0 = rooms[0]
        self.assertEqual(place(word(rooms)), [(x-x0, y-y0) for x, y in rooms])
        # Test every farthest corner and require an antipodal pair.
        contacts = set()
        for x, y in rooms:
            u = 2*x + (2 if x >= 0 else 0)
            v = 2*y + (1 if y >= 0 else -1)
            d2 = u*u + v*v
            self.assertLessEqual(d2, 4*r2)
            if d2 == 4*r2:
                contacts.add((u, v))
        self.assertTrue(any((-u, -v) in contacts for u, v in contacts))

    def test_extreme_and_mixed_patterns(self):
        for b in (7, 9):
            _, rows = layout(b)
            low, high, step = counts(b, rows)
            for n in [low, low+1, high-step+1, high]:
                rooms, r2 = weave(b, n=n)
                self.assertEqual(len(rooms), n)
                self.check_walk(rooms, r2)
            self.check_walk(*weave(b))
            self.check_walk(*weave(b, lambda x: x < .5))

    def test_fixed_length(self):
        for n in (4000, 10001, 23456):
            rooms, r2 = at_length(n)
            self.assertEqual(len(rooms), n)
            self.check_walk(rooms, r2)

    def test_target_profile(self):
        rooms, r2 = weave(11)
        p = boundary_profile(rooms, (Fraction(-1, 2), 0), r2)
        rows = cells(p, 1024)
        self.assertAlmostEqual(sum(c.mean for c in rows)/1024, len(rooms)/(pi*r2))
        self.assertAlmostEqual(score(rows, chords(mitchell, 1024)).rms, .154848592)
        self.assertEqual(p[0][1], (Fraction(31748, 63945), 0))

    def test_uniform_transfers_and_trimming(self):
        for b in (7, 9, 11):
            _, rows = layout(b)
            low, high, step = counts(b, rows, uniform=True)
            for n in (low, low+1, high-step+1, high):
                rooms, r2 = weave(b, n=n, uniform=True)
                self.assertEqual(len(rooms), n)
                self.check_walk(rooms, r2)
            rooms, r2 = weave(b, uniform=True)
            self.check_walk(rooms, r2)
            self.assertFalse(any(x >= 0 and y == 0 for x, y in rooms))

    def test_uniform_prescribed_lengths(self):
        for target, mean in ((lambda x: 0, 0), (lambda x: 1, 1), (lambda x: .4, .4)):
            rooms, r2 = at_length(20003, target, mean, uniform=True)
            self.assertEqual(len(rooms), 20003)
            self.check_walk(rooms, r2)

    def test_invalid_sizes(self):
        for b in (5, 8):
            with self.assertRaises(ValueError):
                weave(b)
        with self.assertRaises(ValueError):
            weave(7, n=10)
