import unittest

from doors import place
from weave import at_length, counts, layout, weave, word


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

    def test_invalid_sizes(self):
        for b in (5, 8):
            with self.assertRaises(ValueError):
                weave(b)
        with self.assertRaises(ValueError):
            weave(7, n=10)
