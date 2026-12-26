"""Occupied fraction of a radial strip column, with angles in radians."""

from fractions import Fraction
from math import atan2, cos, log, sin, tau


def coefficients(sector, r2):
    """Return exact A, B for f = A sec² θ + B csc² θ on this sector."""
    totals = [Fraction(0), Fraction(0)]
    for band in sector.bands:
        totals[band.outer.axis] += band.outer.offset ** 2
        totals[band.inner.axis] -= band.inner.offset ** 2
    return totals[0] / r2, totals[1] / r2


def value(ab, theta):
    """Column thickness, taking the sector's one-sided limit at a boundary."""
    a, b = ab
    # At an axis the corresponding singular term has zero coefficient.
    return (float(a) / cos(theta) ** 2 if a else 0.0) + (
        float(b) / sin(theta) ** 2 if b else 0.0
    )


def moments(ab, lo, hi):
    """Integrate f, (θ - lo) f and f² over a subinterval of one sector."""
    a, b = map(float, ab)
    width = hi - lo
    area = first = square = 0.0
    # The mixed term uses sec² csc² = sec² + csc².
    for weight, other, coord, numerator, sign in ((a, b, cos, sin, 1), (b, a, sin, cos, -1)):
        if not weight:
            continue
        left, right = coord(lo), coord(hi)
        # An antiderivative of sec² is tan, and of csc² is -cot.
        u = sign * numerator(lo) / left
        v = sign * numerator(hi) / right
        delta = sin(width) / (left * right)
        area += weight * delta
        first += weight * (width * v + log(abs(right / left)))
        square += weight * delta * (weight * (1 + (u * u + u * v + v * v) / 3) + 2 * other)
    return area, first, square


def profile(strip):
    """Exact sequence of (starting ray, (A, B)), always cut at due east.

    Coalesce consecutive sectors with the same thickness rule, even if
    individual rooms change. The result can be used as a dictionary key.
    """
    changes = []
    for sector in strip.sectors:
        ab = coefficients(sector, strip.r2)
        if not changes or ab != changes[-1][1]:
            changes.append((sector.start, ab))
    return tuple(changes)


def arcs(profile):
    """Yield (start angle, end angle, coefficients) in radians."""
    starts = [atan2(y, x) % tau for (x, y), _ in profile] + [tau]
    for i, (_, ab) in enumerate(profile):
        yield starts[i], starts[i + 1], ab


def has_jump(profile):
    """Only an axis-aligned ray can overlap a wall for positive length."""
    for i, ((x, y), (a, b)) in enumerate(profile):
        prev_a, prev_b = profile[i-1][1]
        if (x == 0 and b != prev_b) or (y == 0 and a != prev_a):
            return True
    return False
