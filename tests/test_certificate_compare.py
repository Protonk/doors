from itertools import product
from math import isqrt
import unittest

from examples.certificate_compare import (
    detour_transcript,
    detour_bounds,
    corner_retries,
    exact_once_transcript,
    flagship_transcript,
    flagship_word,
    all_flags_for_history,
    middle_expected,
)
from doors_core.reversal import history, path


class CertificateComparisonTests(unittest.TestCase):
    def test_same_detour_bounds_under_three_cutoffs(self):
        # Reuse the same p-bit U values for strict, closed, and wide tests.
        for t in range(2, 1025):
            for upper in (False, True):
                p = (t*t + t + 2).bit_length()
                m = t*t + t + 2
                bounds = detour_bounds(t, upper, p)
                strict = corner_retries(bounds, m+1)
                closed = corner_retries(bounds, m+1, closed=True)
                wide = corner_retries(bounds, m+2, closed=True)
                self.assertEqual(strict, middle_expected(t, upper, 0), (t, upper))
                self.assertEqual(closed != detour_transcript(t, not upper, closed=True),
                                 t not in (2, 5, 90), (t, upper, p, closed))
                self.assertEqual(wide, (False, False, False, False), (t, upper, p))

    def test_p_plus_one_middle_rule_and_power_of_two_exceptions(self):
        for t in range(2, 2049):
            for upper in (False, True):
                self.assertEqual(detour_transcript(t, upper, extra=1),
                                 middle_expected(t, upper, 1), (t, upper))
                self.assertEqual(detour_transcript(t, upper, extra=2),
                                 middle_expected(t, upper, 2), (t, upper))

    def test_exact_then_one_round_erases_both_open_and_closed_bits(self):
        for t in range(2, 2049):
            for upper in (False, True):
                self.assertEqual(exact_once_transcript(t, upper), (False,)*4)
                self.assertEqual(exact_once_transcript(t, upper, closed=True), (False,)*4)

    def test_flagship_closed_visibility_criterion(self):
        # The original p-bit bounds are reused to change only the comparison.
        for j in range(4096):
            u = 7 + 4*j
            m = u*u + u + 12
            p = m.bit_length()
            visible = m - 12 >= 1 << (p-1)
            for bit in (False, True):
                report = flagship_transcript(u, bit)
                self.assertEqual(report["strict"], bit, (j, bit, report))
                self.assertEqual(report["closed"], bit and visible, (j, bit, report))
                self.assertFalse(report["wide"], (j, bit, report))
                self.assertEqual(report["once_strict"], bit, (j, bit, report))
                self.assertFalse(report["once_closed"], (j, bit, report))

    def test_small_exhaustive_full_transcripts(self):
        # Exhaust both one-bit and all four two-bit walks; compare full disk and certificate
        # transcripts, not only the selected arrival.
        for n in (1, 2):
            word_count = 0
            baseline = None
            for bits in product((False, True), repeat=n):
                word_count += 1
                word = flagship_word(bits)
                points = path(word)
                rooms = points[1:-1]
                self.assertEqual(len(rooms), 44*n+30)
                forward = history(rooms)
                backward = history(rooms[::-1])
                transcripts = all_flags_for_history(rooms, forward)
                if baseline is None:
                    baseline = (forward, backward, transcripts)
                else:
                    self.assertEqual((forward, backward), baseline[:2])
                for mode in transcripts:
                    self.assertEqual(len(transcripts[mode]), len(rooms))
                    changed = [i for i, (a, b) in enumerate(zip(transcripts[mode], baseline[2][mode]))
                               if a != b]
                    if mode in ("strict", "once_strict"):
                        expected = [41+28*j for j, bit in enumerate(bits) if bit]
                    elif mode == "closed":
                        expected = [41+28*j for j, bit in enumerate(bits) if j > 0 and bit]
                    else:
                        expected = []
                    self.assertEqual(changed, expected, (n, bits, mode))
            self.assertEqual(word_count, 2**n)

    def test_finite_square_equations_used_by_closed_exception_analysis(self):
        observed = {}
        for d in (15, 31, 47):
            solutions = []
            for r in range(1, 31):
                value = (1 << r) - d
                if value >= 0 and isqrt(value)**2 == value:
                    solutions.append((r, isqrt(value)))
            observed[d] = solutions
        self.assertEqual(observed, {
            15: [(4, 1), (6, 7)],
            31: [(5, 1), (8, 15)],
            47: [(7, 9)],
        })
        # Only the d=31 solution has x=2u+1 with u=7 mod 4 and r>=8.
        self.assertEqual([(r, x) for d, rows in observed.items() for r, x in rows
                          if x % 8 == 7 and r >= 8], [(8, 15)])


if __name__ == "__main__":
    unittest.main()
