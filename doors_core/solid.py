"""Fill a disk with paired rows. See docs/SOLID.md for the bounds."""

from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import islice
from math import isqrt
from typing import NamedTuple


def _cost(m, z, a):
    """Squared diameter needed for a reach a at height ±z."""
    if z == m:
        return (2*a+1)**2 + 4*m*m
    return max((2*a+1)**2 + 4*(z+1)**2, (2*a-1)**2 + 4*(z+2)**2)


def _base(m):
    """Largest odd reaches for D² = 4m² + 9, indexed by positive odd z."""
    d = 4*m*m + 9
    widths = {}
    for z in range(1, m, 2):
        twice = min(isqrt(d - 4*(z+1)**2) - 1, isqrt(d - 4*(z+2)**2) + 1)
        widths[z] = 2*((twice-2)//4) + 1
    widths[m] = 1
    return widths


def _capacity(widths):
    # One reflected pair at the two ends has half weight.
    return 8*sum(widths.values()) - 4*widths[max(widths)]


# Leave five bands at each pole clear of the final diameter certificate.
MARGIN = 10
MIN_ROOMS = _capacity(_base(MARGIN+1))


class SolidPlan(NamedTuple):
    n: int
    reaches: tuple
    r2: Fraction

    def _sweep(self):
        """Yield centers after quarter-turn into weave's (x+½, y) frame."""
        m = len(self.reaches)-1
        for i, (a, b) in enumerate(zip(self.reaches, self.reaches[1:])):
            z = 2*i-m
            sign = 1 if i % 2 == 0 else -1
            for j in range(a+b):
                x = sign*(j-a)
                y = z+j%2
                yield -y-1, x
                yield -y-1, x+sign

    def build(self):
        # The first square is the entrance. Its step into room 1 is north.
        return list(islice(self._sweep(), 1, self.n+1)), self.r2


def solid_plan(n):
    """Plan exactly n rooms with integer comparisons and an antipodal certificate."""
    if n < MIN_ROOMS:
        raise ValueError(f"the solid construction needs at least {MIN_ROOMS} rooms")
    # Find the largest odd height parameter whose base still fits.
    lo, hi = MARGIN//2, MARGIN
    while _capacity(_base(2*hi+1)) <= n:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if _capacity(_base(2*mid+1)) <= n:
            lo = mid
        else:
            hi = mid
    m = 2*lo+1
    widths = _base(m)
    size = _capacity(widths)
    queue = [(_cost(m, z, a+2), z) for z, a in widths.items()]
    heapify(queue)
    while True:
        d, z = heappop(queue)
        gain = 8 if z == m else 16
        if size+gain > n:
            # The final pair must survive the trim. Move it in from either pole.
            if z > m-MARGIN:
                d, z = min(item for item in queue if item[1] <= m-MARGIN)
            widths[z] += 2
            reaches = tuple(widths[abs(y)] for y in range(-m, m+1, 2))
            return SolidPlan(n, reaches, Fraction(d, 4))
        widths[z] += 2
        size += gain
        heappush(queue, (_cost(m, z, widths[z]+2), z))


def inner_radius2(rooms):
    """Squared radius covered in every direction about stored (−½, 0)."""
    occupied = set(rooms)
    if (0, 0) not in occupied or (-1, 0) not in occupied:
        return Fraction(0)
    # The nearest missing square shares an edge with an occupied square.
    # Work in doubled units to include the half-integral horizontal walls.
    nearest = min((2*max(u, -u-1))**2 + max(0, 2*abs(v)-1)**2
                  for x, y in occupied
                  for u, v in ((x-1, y), (x+1, y), (x, y-1), (x, y+1))
                  if (u, v) not in occupied)
    return Fraction(nearest, 4)
