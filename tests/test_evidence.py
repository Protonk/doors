"""Finite counterparts of the observations and counts in the paper."""

from fractions import Fraction as Q
from itertools import product
import unittest

from python.doors_core.reversal import history, path, supports
from python.doors_core.walk import corners, squared_distance, valid_runs
from python.doors_core.certificates import all_flags_for_history, flagship_word


def contacts(rooms, disk):
    center, r2 = disk
    return {(i, c) for i, room in enumerate(rooms, 1) for c in corners([room])
            if squared_distance(c, center) == r2}


def numbered_supports(rooms, disks):
    return [frozenset(supports(rooms[:i], d)) for i, d in enumerate(disks, 1)]


class EvidenceTests(unittest.TestCase):
    def test_candidate_review(self):
        a, b = (path(word)[1:-1] for word in ("LLRLR", "LLRRL"))
        da, db = history(a), history(b)
        self.assertEqual(a[:-1], b[:-1])
        self.assertEqual(da[:-1], db[:-1])
        self.assertEqual(da[-1], ((-1, -1), Q(9, 2)))
        self.assertEqual(db[-1], ((-1, Q(-1, 2)), Q(13, 4)))
        self.assertFalse(list(supports(b, da[-1])))
        self.assertEqual([s.rooms for s in supports(a, da[-1])], [(1, 5)])
        expected = [[9, 5, 5, 1], [5, 9, 1, 5]]
        for rs, row in zip((a, b), expected):
            self.assertEqual([2*squared_distance(c, da[-1][0]) for c in corners(rs[-1:])], row)
            self.assertTrue(all(squared_distance(c, da[-1][0]) <= da[-1][1] for c in corners(rs)))
            self.assertEqual(all_flags_for_history(rs, da)["strict"], (False,)*4 + (True,))
        self.assertEqual(sorted(expected[0]), sorted(expected[1]))

    def test_review_and_recovery(self):
        # Four labels suffice for every partition of the four inputs.
        # Include non-coordinate observations such as parity.
        messages = list(product((0, 1), repeat=2))
        for labels in product(range(4), repeat=4):
            recovers = len(set(labels)) == len(messages)
            reviews = True
            for proposal in messages:
                verdicts = {}
                for observed, bits in zip(labels, messages):
                    ok = all(bit <= y for bit, y in zip(bits, proposal))
                    if verdicts.setdefault(observed, ok) != ok:
                        reviews = False
            self.assertEqual(reviews, recovers, labels)

    def test_support_families(self):
        for n in (1, 2):
            base = path(flagship_word([0]*n))[1:-1]
            for direction in (1, -1):
                original = base[::direction]
                disks = history(original)
                families = numbered_supports(original, disks)
                self.assertTrue(all(families))
                for bits in product((0, 1), repeat=n):
                    rooms = path(flagship_word(bits))[1:-1][::direction]
                    self.assertEqual(history(rooms), disks)
                    self.assertEqual(numbered_supports(rooms, disks), families)
                    changed = [i for i, d in enumerate(disks, 1)
                               if contacts(rooms[:i], d) != contacts(original[:i], d)]
                    # Contact of the previous arrival persists through the rejoin.
                    self.assertEqual(changed, [42 + 28*j + t for j, b in enumerate(bits)
                                               if b and direction == 1 for t in (0, 1)])

    def test_counts(self):
        # OEIS A322419, indices 2 through 15. Include the two gates.
        for n, count in enumerate([4, 8, 12, 20, 32, 52, 84, 136, 220, 356, 564, 904, 1448, 2320], 1):
            self.assertEqual(2*sum(1 for _ in valid_runs(n)), count)
        # OEIS A001787 counts the zeros over the full n-dimensional cube.
        for n, count in enumerate([1, 4, 12, 32, 80, 192, 448, 1024], 1):
            self.assertEqual(sum(b.count(0) for b in product((0, 1), repeat=n)), count)
