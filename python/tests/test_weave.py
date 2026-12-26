from fractions import Fraction
from math import atan2, cos, pi, sin, tau
from sys import float_info
import unittest

from ..doors_core.fit import cells, score
from ..doors_core.solid import MIN_ROOMS, inner_radius2, solid_plan
from ..doors_core.targets import chords, mitchell
from ..doors_core.thickness import boundary_profile
from ..doors_core.walk import place
from ..doors_core.weave import (at_length, counts, layout, neighbor_plans, plan,
                              smallest_shift, target_value, weave, word)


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

    def test_solid_gates_trim_and_diameters(self):
        # Every prefix cut, including the first change of band count.
        with self.assertRaises(ValueError):
            solid_plan(MIN_ROOMS-1)
        for n in list(range(MIN_ROOMS, 421)) + [1992, 5664, 37920, 50000]:
            p = solid_plan(n)
            m = len(p.reaches)-1
            rooms, r2 = p.build()
            self.assertEqual(len(rooms), n)
            self.check_walk(rooms, r2)
            self.assertEqual(p.reaches, p.reaches[::-1])
            self.assertTrue(all(a > 0 and a % 2 for a in p.reaches))
            self.assertGreaterEqual(inner_radius2(rooms), (m-5)**2)
            self.assertLessEqual(r2, (m+5)**2)

    def test_solid_same_length(self):
        old, r2 = weave(11, lambda _: 1, uniform=True)
        self.assertEqual((len(old), 4*r2), (37920, 63945))
        new = solid_plan(len(old)).build()
        self.assertEqual(4*new[1], 49825)
        for uniform, neighbors in [(False, False), (True, False), (True, True)]:
            self.assertEqual(at_length(len(old), lambda _: 1, mean=1,
                                       uniform=uniform, neighbors=neighbors), new)
        # A near-unit mean is a distinct target.
        g = Fraction(1) - Fraction(1, 2**80)
        self.assertNotEqual(at_length(len(old), lambda _: g, mean=g)[1], new[1])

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
            for neighbors in (False, True):
                rooms, r2 = at_length(20003, target, mean, uniform=True, neighbors=neighbors)
                self.assertEqual(len(rooms), 20003)
                self.check_walk(rooms, r2)

    def test_threshold_endpoints(self):
        low, high, _ = counts(7, layout(7)[1], uniform=True)
        self.assertEqual([p.b for p in neighbor_plans(low)], [7])
        self.assertEqual(plan(7, lambda x: 0, low, uniform=True).threshold, 0)
        self.assertEqual(plan(7, lambda x: 1, high, uniform=True).threshold, 0)
        natural, _ = weave(7, uniform=True)
        p = plan(7, n=len(natural), uniform=True)
        self.assertEqual(p.threshold, 0)
        self.assertEqual(p.build()[0], natural)

    def test_neighbors_at_capacity(self):
        choices = list(neighbor_plans(230396))
        self.assertEqual([p.b for p in choices], [17, 19])
        self.assertAlmostEqual(choices[0].threshold, -.866259, places=6)
        self.assertAlmostEqual(choices[1].threshold, .043723, places=6)
        self.assertIs(smallest_shift(choices), choices[1])
        self.assertEqual(choices[0].tall, plan(17, lambda x: 1, uniform=True).tall)
        self.assertEqual(next(neighbor_plans(230397)).b, 19)

    def test_target_roundoff(self):
        # The b=139 block that triggered sqrt of a tiny negative number.
        x = atan2(4934, -13106) / tau
        self.assertTrue(.99999999999999 < target_value(mitchell, x) <= 1)
        eps = float_info.epsilon
        for g in (-eps, 1 + 3*eps):
            endpoint = round(g)
            self.assertEqual(weave(7, lambda _: g, uniform=True),
                             weave(7, lambda _: endpoint, uniform=True))
        identity = lambda t: cos(tau*t)**2 + sin(tau*t)**2
        # Exercise the sampled slab path directly. A declared mean of 1
        # bypasses these floating-point evaluations in at_length.
        rooms, r2 = weave(11, identity, n=20003, uniform=True)
        self.assertEqual(len(rooms), 20003)
        self.check_walk(rooms, r2)

    def test_out_of_range_targets(self):
        for g in (-1e-10, 1+1e-10, float("nan"), float("inf")):
            for uniform in (True, False):
                with self.assertRaisesRegex(ValueError, "target at"):
                    weave(7, lambda _: g, uniform=uniform)

    def test_invalid_sizes(self):
        for b in (5, 8):
            with self.assertRaises(ValueError):
                weave(b)
        with self.assertRaises(ValueError):
            weave(7, n=10)
