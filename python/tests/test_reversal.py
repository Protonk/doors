from fractions import Fraction
from itertools import product
from math import sqrt
import unittest
from xml.etree import ElementTree

from ..doors_core.reversal import (alternative, census, classify, contacts, decisions,
                                 history, interior_tail, knowledge, matching_walks, path, register,
                                 reverse, summarize, supports)
from ..doors_core.walk import corners, enclosing_circle, place, squared_distance, valid_runs
from ..examples.reversal import EXAMPLES, svg


def forced(points):
    return {k for k, t in enumerate(decisions(points), 1) if t == "compulsion"}


class WalkerTests(unittest.TestCase):
    def test_half_search_agrees_with_full_search(self):
        full = set()
        for n in range(1, 14):
            for w, _ in valid_runs(n):
                p = path(w)
                if w[0] == "L" and decisions(p) == decisions(p[::-1]):
                    full.add(w)
        self.assertEqual(full, set(matching_walks(13)))
        self.assertFalse(list(matching_walks(13, exceptions_only=True)))

    def test_reversal_and_registration(self):
        for n in range(1, 11):
            for letters in product("LR", repeat=n):
                w = "".join(letters)
                v = reverse(w)
                self.assertEqual(reverse(v), w)
                self.assertEqual(place(w) is None, place(v) is None)
                if place(w) is not None:
                    p = path(w)
                    self.assertEqual([register(q, p) for q in path(v)], p[::-1])

    def test_local_only(self):
        self.assertEqual(reverse("LLR"), "LRR")
        self.assertEqual(decisions(path("LLR")), ("choice", "choice", "compulsion"))
        self.assertEqual(decisions(path("LRR")), ("choice",)*3)
        # This legal exit would be a dead end if made into one more room.
        p = path("LRLLRLLRLL")
        self.assertEqual(classify(p[-2], p[-1], set(p)), "failure")
        self.assertIsNone(place("LRLLRLLRLLL"))
        self.assertIsNone(place("LRLLRLLRLLR"))
        with self.assertRaises(ValueError):
            path("LLL")

    def test_contact_ledger(self):
        for n in range(1, 13):
            largest = 0
            for word, _ in valid_runs(n):
                p = path(word)
                f, b = forced(p), forced(p[::-1])
                ledger = [(i, j) for i, j, active in contacts(p) if active]
                self.assertEqual(sorted(f), sorted(j for i, j in ledger if j <= n))
                self.assertEqual(sorted(b), sorted(n+1-i for i, j in ledger if i))
                self.assertNotIn("failure", decisions(p))
                self.assertEqual({(n+1-j, n+1-i, a) for i, j, a in contacts(p)},
                                 set(contacts(p[::-1])))
                largest = max(largest, len(f)-len(b))
            self.assertEqual(largest, (n >= 3) + (n >= 11))

    def test_long_and_passive_contacts(self):
        ledger = list(contacts(path("LLRRLRRLRRLL")))
        self.assertIn((1, 12, True), ledger)
        self.assertIn((2, 11, False), ledger)
        for m in range(1, 10):
            p = path("LLRR"*m + "LRRL" + "RRLL"*m)
            n = len(p)-2
            edges = set(contacts(p))
            for j in range(m+1):
                self.assertIn((4*j+1, n-4*j, True), edges)
            p = path("LLRLLRLLRLR" + ("LR"*m))
            self.assertEqual(len(forced(p))-len(forced(p[::-1])), 2)


class AppraiserTests(unittest.TestCase):
    def test_disks_and_certificates(self):
        cache = {}
        for n in range(1, 10):
            for w, rooms in valid_runs(n):
                p = path(w)
                h = history(rooms, cache)
                self.assertEqual(h[-1], enclosing_circle(rooms))
                for (a, r), (b, s) in zip(h, h[1:]):
                    self.assertEqual(a != b, r < s)
                    self.assertLessEqual(squared_distance(a, b), s-r)
                rev = history(place(reverse(w)), cache)
                registered = tuple((register(c, p), r) for c, r in rev)
                self.assertEqual(registered, history(rooms[::-1]))
                evidence = list(supports(rooms, h[-1]))
                self.assertEqual(min(max(e.rooms) for e in evidence), summarize(h).established)
                self.assertEqual(n+1-max(min(e.rooms) for e in evidence),
                                 summarize(registered).established)

    def test_triple_support(self):
        rooms = place("LLRRLRRLLR")
        disk = enclosing_circle(rooms)
        witness, = supports(rooms, disk)
        self.assertEqual(witness.rooms, (1, 3, 10))
        self.assertEqual(len(witness.corners), 3)
        self.assertEqual(enclosing_circle([rooms[i-1] for i in witness.rooms]), disk)

    def test_same_radius_history_maximum_discrepancy(self):
        p = path("LLRLLRLLRLR")
        self.assertEqual(forced(p), {3, 6, 9, 11})
        self.assertEqual(forced(p[::-1]), {6, 9})
        f, b = history(p[1:-1]), history(p[-2:0:-1])
        self.assertEqual([r for c, r in f], [r for c, r in b])
        self.assertEqual(summarize(f), summarize(b))

    def test_linear_revision_gap(self):
        for m in range(6):
            p = path("LRL" + "LRRL"*m)
            self.assertEqual(len(forced(p)), 2*m)
            self.assertEqual(len(forced(p[::-1])), 2*m)
            f, b = [summarize(history(q[1:-1])) for q in (p, p[::-1])]
            self.assertEqual(len(f.revisions), 3*m+2)
            self.assertEqual(len(b.revisions), 2*m+2)
            self.assertAlmostEqual(f.travel-b.travel, m/sqrt(2))

    def test_early_diameter(self):
        for k in (1, 2, 5, 12):
            p = path(interior_tail(k))
            self.assertEqual(len(p)-2, 12*k*k + 42*k + 3)
            center = (Fraction(12*k-1, 2), Fraction(12*k+1, 2))
            r2 = ((12*k+1)**2 + 1)//2
            self.assertTrue(all(squared_distance(c, center) <= r2 for c in corners(p[1:-1])))
            support, = supports(p[1:-1], (center, r2))
            self.assertEqual(support.rooms, (1, 24*k+3))
            # Before the last sweep we can still head out of the disk.
            n = len(p)-2
            length = 12*k+6
            other = interior_tail(k)[:n-length-1] + "R" + "RL"*(length//2)
            self.assertEqual(len(other), n)
            self.assertGreater(squared_distance(path(other)[-2], center), r2)
        p = path(interior_tail(1))
        self.assertEqual(summarize(history(p[1:-1])).established, 27)
        self.assertEqual(summarize(history(p[-2:0:-1])).established, 57)

    def test_knowledge_matches_all_completions(self):
        for n in range(1, 9):
            for w, reading in census(n).items():
                p = path(w)
                h = history(p[1:-1])
                self.assertEqual(knowledge(p, h), reading.prediction)
                self.assertEqual(reading.geometry, summarize(h))
                self.assertEqual(reading.certified, max(reading.prediction, h.index(h[-1])+1))

    def test_hit_leave_return_and_prediction(self):
        p = path("RRLRRLRRLRLRRLRLR")
        h = history(p[1:-1])
        s = summarize(h)
        self.assertEqual((s.first_center, s.last_departure, s.established), (3, 4, 17))
        self.assertEqual(knowledge(p, h), 16)
        self.assertIsNone(knowledge(p, h, known_length=False))
        r = history(p[-2:0:-1])
        self.assertEqual(summarize(r).established, 11)
        self.assertEqual(knowledge(p[::-1], r), 15)

    def test_unknown_horizon(self):
        p = path("LRRLRLRRLRLRRLRRLR")
        h = history(p[1:-1])
        self.assertEqual(knowledge(p, h, known_length=False), 17)
        other = alternative(p[:17], h[-1])
        self.assertEqual(other[:17], p[:17])
        self.assertNotEqual(enclosing_circle(other[1:-1]), h[-1])

    def test_drawings(self):
        for w in ("L", *EXAMPLES):
            p = path(w)
            drawing = svg(w, p, history(p[1:-1]), history(p[-2:0:-1]))
            ElementTree.fromstring(drawing)
            self.assertIn("Forward    " + w, drawing)
            self.assertIn("Reverse    " + reverse(w), drawing)
