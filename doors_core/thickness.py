"""Occupied fraction of a radial strip column, with angles in radians."""

from collections import defaultdict
from fractions import Fraction
from math import atan2, ceil, cos, floor, gcd, log, sin, tau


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
    """Exact rules on open sectors, always cut at due east.

    Coalesce consecutive sectors with the same thickness rule, even if
    individual rooms change. The key identifies profiles up to values
    on wall rays. Use closed_axis for those pointwise values.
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
    """Test for unequal one-sided limits, ignoring isolated wall-ray values."""
    for i, ((x, y), (a, b)) in enumerate(profile):
        prev_a, prev_b = profile[i-1][1]
        if (x == 0 and b != prev_b) or (y == 0 and a != prev_a):
            return True
    return False


def closed_axis(rooms, center, r2, axis):
    """Exact thickness on (+x, −x) for axis 0 or (+y, −y) for axis 1.

    On a wall, two rows or columns contribute. Their projected intervals
    either coincide or have disjoint interiors, so count each position once.
    """
    if axis not in (0, 1):
        raise ValueError("axis must be 0 or 1")
    half = Fraction(1, 2)
    cross = center[1-axis]
    lines = {ceil(cross-half), floor(cross+half)}
    positions = {r[axis] for r in rooms if r[1-axis] in lines}

    def mass(sign):
        total = Fraction(0)
        for pos in positions:
            d = sign * (pos - center[axis])
            total += max(0, d+half)**2 - max(0, d-half)**2
        return total / r2

    return mass(1), mass(-1)


def boundary_profile(rooms, center, r2):
    """Same as profile(Strip(rooms)), via exposed walls and a known circle.

    An oriented, counterclockwise wall contributes +d² when the ray leaves
    the square and -d² when it enters. Start and stop that contribution at
    the two corner directions. Shared walls cancel before the sweep.
    """
    scale = 2 * center[0].denominator * center[1].denominator
    cx, cy = (int(scale * c) for c in center)
    changes = defaultdict(lambda: [0, 0])
    changes[1, 0] = [0, 0]  # Keep the due-east cut even on a smooth arc.
    total = [0, 0]

    def direction(x, y):
        g = gcd(x, y)
        return x // g, y // g

    def order(p):
        x, y = p
        t = Fraction(x, abs(x) + abs(y))
        return 1-t if y >= 0 else 3+t

    room_set = set(rooms)
    for x, y in rooms:
        for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            if (x+dx, y+dy) in room_set:
                continue
            u = x*scale - cx + dx*(scale//2)
            v = y*scale - cy + dy*(scale//2)
            distance = dx*u + dy*v
            if not distance:
                continue
            a = direction(u + dy*(scale//2), v - dx*(scale//2))
            b = direction(u - dy*(scale//2), v + dx*(scale//2))
            if distance < 0:
                a, b = b, a
            axis = 0 if dx else 1
            delta = distance * abs(distance)
            changes[a][axis] += delta
            changes[b][axis] -= delta
            if order(a) > order(b):
                total[axis] += delta

    result = []
    for x, y in sorted(changes, key=order):
        da, db = changes[x, y]
        if not da and not db and result:
            continue
        total[0] += da
        total[1] += db
        norm = abs(x) + abs(y)
        ray = Fraction(x, norm), Fraction(y, norm)
        result.append((ray, tuple(Fraction(t, scale**2) / r2 for t in total)))
    return tuple(result)
