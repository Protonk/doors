"""Bound the error on smooth arcs and check individual wall rays."""

from fractions import Fraction
from math import atan, degrees, log, pi, tau

from .targets import mitchell
from .thickness import arcs, boundary_profile, closed_axis, value
from .weave import check

PEAK = tau * (1/log(2) - 1)
WEAVE_CENTER = (Fraction(-1, 2), 0)


def monotone(ab, lo, hi):
    """Cut where either the target or the thickness changes monotonicity."""
    a, b = ab
    cuts = [PEAK, pi/2, pi, 3*pi/2]
    if a and b and a*b > 0:
        # A sec² + B csc² is stationary when tan⁴ = B/A.
        t = atan(float(b/a)**.25)
        cuts.extend((t, pi-t, pi+t, tau-t))
    return [lo] + sorted(t for t in cuts if lo < t < hi) + [hi]


def peak_error(pieces, tolerance=1e-6):
    """Estimate the supremum over open sectors, including both one-sided limits.

    On monotone pieces, all values lie between the endpoints. Subdivide
    while pairing opposite endpoints could improve the best error by more
    than tolerance. Bounds use ordinary floating-point arithmetic.
    """
    if tolerance <= 0:
        raise ValueError("use a positive tolerance")
    best = (0., 0.)
    for lo, hi, ab in pieces:
        cuts = monotone(ab, lo, hi)
        samples = [(t, value(ab, t), mitchell(t/tau)) for t in cuts]
        stack = list(zip(samples, samples[1:]))
        while stack:
            left, right = stack.pop()
            u, f, g = left
            v, h, k = right
            best = max(best, (abs(f-g), u), (abs(h-k), v))
            if max(abs(f-k), abs(h-g)) > best[0] + tolerance:
                t = (u+v)/2
                if u < t < v:
                    mid = (t, value(ab, t), mitchell(t/tau))
                    stack.extend(((left, mid), (mid, right)))
    return best


def axis_error(rooms, r2):
    """Closed squares can contribute from either side of the vertical diameter."""
    # Centers are (x+1/2, y). No horizontal wall goes through the origin.
    vertical = closed_axis(rooms, WEAVE_CENTER, r2, axis=1)
    for thickness, t in zip(vertical, (pi/2, 3*pi/2)):
        yield abs(float(thickness) - mitchell(t/tau)), t


def measure(rooms, r2):
    """Measure a weave in its stored coordinates, with its known center."""
    check(rooms)
    p = boundary_profile(rooms, WEAVE_CENTER, r2)
    bins = [[] for _ in range(360)]
    for lo, hi, ab in arcs(p):
        for i in range(max(0, int(degrees(lo))-1), min(360, int(degrees(hi))+2)):
            a, b = max(lo, tau*i/360), min(hi, tau*(i+1)/360)
            if a < b:
                bins[i].append((a, b, ab))
    peaks = [peak_error(pieces) for pieces in bins]
    for error, angle in axis_error(rooms, r2):
        i = round(degrees(angle))
        peaks[i] = max(peaks[i], (error, angle))
    return value(p[0][1], 0), peaks
