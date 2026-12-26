"""Binary interval arithmetic for the independent Python checks."""

from fractions import Fraction as F
from itertools import product


def outward(p, lo, hi):
    """Exact rational endpoints, rounded independently, no exponent cutoff."""
    def floor(q):
        if not q:
            return F(0)
        e = abs(q.numerator).bit_length() - q.denominator.bit_length()
        if abs(q) < F(2)**e:
            e -= 1
        step = F(2)**(e + 1 - p)
        return (q // step) * step
    return floor(lo), -floor(-hi)


def distance(p, corner, center):
    squares = []
    for x, c in zip(corner, center):
        a, b = outward(p, x, x)
        l, h = outward(p, c, c)
        dx = outward(p, a - h, b - l)
        products = [u*v for u, v in product(dx, repeat=2)]
        squares.append(outward(p, min(products), max(products)))
    return outward(p, *(sum(v) for v in zip(*squares)))
