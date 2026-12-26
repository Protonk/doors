from fractions import Fraction as F
from itertools import combinations, product
import unittest
from xml.etree import ElementTree

from ..examples.cantor import DEFAULT, FIGURES, data_script, message_svg

from ..doors_core.cantor import (
    appraise, candidates, check_instrument, counters, decode, distinguishing_omissions,
    forks, hallway, message, obstruction, pooled_walk, recover_pair, samples,
    signal, staircase, travel, weights,
)
from ..doors_core.reversal import history, path, supports
from ..doors_core.walk import corners, enclosing_circle, place, squared_distance


UP = "RLLRRLRRLRLLRRLLRLRRLRRLLR"
DOWN = "RLLRRLRRLRLRLLRLRLRRLRRLLR"


class AppraisalTests(unittest.TestCase):
    def test_hallway(self):
        self.assertEqual(hallway([0]*3), "RLRLLRRLLRRLLRRL")
        for n in range(1, 5):
            for bits in product((0, 1), repeat=n):
                p = path(hallway(bits))
                self.assertEqual(p[-1], (2, 2*n+2))
                self.assertEqual(len(p)-2, 4*n+4)
                d = n+F(3, 2)
                for rooms, b in [(p[1:-1], n-sum(bits)), (p[-2:0:-1], sum(bits))]:
                    self.assertEqual(travel(appraise(rooms)), (d, d+b, b))

    def test_supplied_words_and_support(self):
        self.assertEqual((message([1]), message([0])), (UP, DOWN))
        a, b = place(UP), place(DOWN)
        self.assertEqual([i for i in range(26) if a[i] != b[i]], [12, 13])
        for step in (1, -1):
            self.assertEqual(history(a[::step]), history(b[::step]))
        for rooms, start, indices, y, r2 in [
                (a, 0, (1, 13), 1, F(17, 2)), (b, 0, (5, 13), 1, F(17, 2)),
                (a, 1, (4, 13), F(3, 2), F(29, 4)), (b, 1, (5, 13), 1, F(17, 2))]:
            retained = rooms[start:13]
            disk = enclosing_circle(retained)
            self.assertEqual(disk, ((2, y), r2))
            self.assertIn(indices, [tuple(i+start for i in s.rooms)
                                    for s in supports(retained, disk)])

    def test_complete_histories(self):
        for n in range(1, 4):
            base = place(message([0]*n))
            original = history(base)
            modified = appraise(base, [1])
            for bits in product((0, 1), repeat=n):
                p = path(message(bits))
                self.assertEqual(len(p)-2, 4*n+22)
                self.assertEqual(p[-1], (2*n+7, -1))
                for rooms, expected in ((p[1:-1], bits), (p[-2:0:-1], bits[::-1])):
                    full, skip = appraise(rooms), appraise(rooms, [1])
                    reference = original if rooms[0] == (0, 0) else appraise(base[::-1])
                    self.assertEqual(full, reference)
                    self.assertEqual(skip, (None,)+history(rooms[1:]))
                    for offset in range(3):
                        self.assertEqual(decode(samples(skip, offset)), expected)
                    if rooms[0] == (0, 0):
                        self.assertEqual([i for i, d in enumerate(skip) if d != modified[i]],
                                         [12+4*j+k for j, bit in enumerate(bits)
                                          if bit for k in range(3)])
                self.assertEqual(p[-2:0:-1],
                                 [(2*n+7-x, y) for x, y in place(message(bits[::-1]))])

    def test_other_observer(self):
        for bits in product((0, 1), repeat=3):
            rooms = place(message(bits))
            h = appraise(rooms, [5])
            self.assertEqual(samples(h, 1),
                             tuple(1 if bit else max(F(1, 2), F(7-2*j, 8))
                                   for j, bit in enumerate(bits)))
            self.assertEqual(decode(samples(appraise(rooms, [1]))), bits)
        self.assertEqual(distinguishing_omissions(place(UP), place(DOWN)), {1, 5})

    def test_figures(self):
        script = data_script(tuple(map(int, DEFAULT)))
        self.assertEqual(script, (FIGURES/"cantor-data.js").read_text(encoding="utf-8"))
        svg = message_svg()
        ElementTree.fromstring(svg)
        self.assertEqual(svg, (FIGURES/"cantor.svg").read_text(encoding="utf-8"))

    def test_minimal_fork(self):
        self.assertEqual([forks(k) for k in range(3, 14)],
                         [(n, 0) for n in (1, 2, 2, 4, 6, 10, 16, 26, 42, 68)]+[(106, 4)])

    def test_fixed_omissions_and_window(self):
        a, b = place(UP)[:14], place(DOWN)[:14]
        c, d = place("RLLRLRLLRLLRLL"), place("RLLRLRLLRLLRRL")
        self.assertEqual(appraise(a), appraise(b))
        self.assertEqual(appraise(c), appraise(d))
        self.assertEqual(distinguishing_omissions(a, b), {1, 5})
        self.assertEqual(distinguishing_omissions(c, d), {2, 10})
        self.assertEqual(len({appraise(p, [1, 2]) for p in (a, b, c, d)}), 4)
        self.assertEqual(appraise(a, [1, 2], window=2)[:4],
                         (None, None, enclosing_circle(a[2:3]), enclosing_circle(a[2:4])))
        # Moving the common Q one visit later reverses the effect of omission 1.
        def prepend(rooms):
            return [(0, 0)] + [(y+1, x) for x, y in rooms[:13]]
        u, v = prepend(a), prepend(b)
        self.assertNotEqual(appraise(u), appraise(v))
        self.assertEqual(appraise(u, [1]), appraise(v, [1]))
        self.assertNotEqual(appraise(u, window=12), appraise(v, window=12))

    def test_delayed_start(self):
        paths = [place(w) for w in ("RLLRLRLRRLRRLLR", "RLLRLRLRRLRRLRL",
                                    "RLLRRLLRRLLRRLL", "LRRLRLLRRLLRRLL")]
        self.assertEqual(len({appraise(p, [11]) for p in paths}), 4)
        for delay in range(16):
            a, b = paths[:2] if delay <= 2 else paths[2:]
            omit = range(1, delay+1)
            self.assertEqual(appraise(a, omit), appraise(b, omit))

    def test_no_fixed_policy(self):
        a, b, c, p, q = map(place, obstruction())
        differing = lambda u, v: {i for i in range(37) if u[i] != v[i]}
        self.assertEqual(differing(a, b), {1, 2})
        self.assertEqual(differing(a, c), {25, 26})
        self.assertEqual(differing(p, q), {36})
        self.assertEqual(enclosing_circle(p[:36])[1], 85)
        for i, j in product((1, 2), (25, 26)):
            m, r = enclosing_circle([p[i], p[j]])
            self.assertGreaterEqual(r, 66)
            for z in corners([p[-1], q[-1]]):
                self.assertLessEqual(squared_distance(z, m), 22)
        def adaptive(rooms):
            omit = range(5, 37) if appraise(rooms[:4])[-1][0][0] == 1 else ()
            return appraise(rooms, omit)
        self.assertEqual(len({adaptive(r) for r in (a, b, c, p, q)}), 5)


class InstrumentTests(unittest.TestCase):
    def test_all_promised_inputs_and_trade(self):
        self.assertEqual(check_instrument(), (2081, [(1, 10, 16), (2, 8, 17)]))
        for s in [(1, 10), (1, 10, 16), (2, 8, 17)]:
            p = place(message(signal(s)))
            self.assertEqual(len(p), 278)
            y = samples(appraise(p, [1]))
            self.assertEqual(decode(y), signal(s))
            totals = counters(decode(y))
            self.assertEqual(candidates(totals), s if len(s) == 2 else (1, 2, 8, 9, 10, 16, 17))

    def test_shrinking_one_detour(self):
        # In thousandths of a room the rectangles have integer side lengths.
        # The convex hull of four unit squares at the extremes is the
        # rectangle, so the ordinary exact disk routine suffices.
        n, j = 2997, 1498
        k = 13+4*j

        def height(rooms, count):
            rows = {}
            for i, (x, y) in enumerate(rooms[1:count], 2):
                w = 499 if i in (k, k+1) else 500
                lo, hi = 1000*x-w, 1000*x+w
                a, b = rows.get(y, (lo, hi))
                rows[y] = min(a, lo), max(b, hi)
            centers = [(x, 1000*y+v) for y, (lo, hi) in rows.items()
                       for x in (lo+F(1, 2), hi-F(1, 2))
                       for v in (-F(999, 2), F(999, 2))]
            return enclosing_circle(centers)[0][1]/1000

        for bit in (0, 1):
            bits = [0]*n
            bits[j] = bit
            p = place(message(bits))
            for rooms in (p, p[::-1]):
                self.assertEqual(height(rooms, k), F(3, 2))
                self.assertEqual(height(rooms, k+1) > F(5, 4), bool(bit))

    def test_pair_pooling(self):
        for bits in product((0, 1), repeat=2):
            p = place(message(bits))
            d = enclosing_circle([p[12], p[16]])
            self.assertEqual(d[0][1], sum(bits))
            self.assertEqual(4*d[1], 9+(1+2*abs(bits[0]-bits[1]))**2)

    def test_screen_four_at_once(self):
        for active in [()] + [(i,) for i in range(64)]:
            rooms = place(message(signal(active)))
            answer = ()
            for j in range(0, 64, 4):
                selected = [rooms[4*j+k-1] for k in (14, 17, 22, 25)]
                (_, y), r2 = enclosing_circle(selected)
                if y == 0:
                    self.assertEqual(r2, F(37, 4))
                    continue
                left, right = {1: (0, 3), F(1, 6): (1, 2)}[y]
                self.assertEqual(r2, F(45, 4) if y == 1 else F(85, 9))
                (_, height), _ = enclosing_circle([selected[left]])
                answer = (j+left if height else j+right,)
                break
            self.assertEqual(answer, active)

    def test_staircase(self):
        for bits in product((0, 1), repeat=4):
            p = place(staircase(bits))
            for j in range(1, 5):
                self.assertEqual(enclosing_circle(p[:6*j+1])[0][1], F(j, 2)+sum(bits[:j]))
        a, b = weights()
        for k in range(3):
            for s in combinations(range(64), k):
                first = sum(a[j] for j in s)
                total = first + sum(b[j] for j in s)
                self.assertEqual(recover_pair(first, total), s)
        w, visits = pooled_walk((1, 10))
        self.assertEqual(visits, (12481, 25315))
        rooms = place(w)
        readings = []
        for k in visits:
            # Verify containment and the forcing opposite corners in doubled units.
            x, y = rooms[k-1]
            for u, v in rooms[:k]:
                self.assertTrue(0 <= u <= x and 0 <= v <= y)
            readings.append(F(y, 2)-F(k-1, 12))
        self.assertEqual(recover_pair(*readings), (1, 10))
