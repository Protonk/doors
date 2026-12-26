"""Least-squares approximations of angular thickness over one full turn."""

from math import fsum, sqrt, tau
from sys import float_info
from typing import NamedTuple, Optional

from .thickness import arcs, moments


class Cell(NamedTuple):
    """Integrals of f, t f and f² in the cell's local coordinate 0 <= t <= 1."""
    mean: float
    first: float
    square: float

    def loss(self, left, right):
        """Mean squared error against the line joining left and right."""
        product = left * self.mean + (right - left) * self.first
        return self.square - 2 * product + (left**2 + left*right + right**2) / 3

    def join(self, other):
        """Combine equal cells by mapping their local t to t/2 and (1+t)/2."""
        return Cell((self.mean + other.mean) / 2,
                    (self.first + other.mean + other.first) / 4,
                    (self.square + other.square) / 2)


def intervals(profile, count):
    """Split at both wall changes and uniform cell boundaries before integrating."""
    width = tau / count
    for start, end, ab in arcs(profile):
        for i in range(int(start / width), min(count, int(end / width) + 1)):
            lo, hi = max(start, i * width), min(end, (i + 1) * width)
            if hi > lo:
                yield i, lo, hi, ab


def cells(profile, count):
    width = tau / count
    rows = [[0., 0., 0.] for _ in range(count)]
    for i, lo, hi, ab in intervals(profile, count):
        area, first, square = moments(ab, lo, hi)
        rows[i][0] += area / width
        rows[i][1] += (first + (lo - i * width) * area) / width**2
        rows[i][2] += square / width
    return [Cell(*row) for row in rows]


def linear(rows):
    """Fit shared knot heights. The last segment wraps back to the first knot."""
    # Normal equations are h[i-1] + 4 h[i] + h[i+1] = rhs[i].
    rhs = [6 * (rows[i-1].first + c.mean - c.first) for i, c in enumerate(rows)]
    h = [c.mean for c in rows]
    # Each simultaneous update halves the maximum error bound.
    for _ in range(54):
        h = [(r - h[i-1] - h[(i+1) % len(h)]) / 4 for i, r in enumerate(rhs)]
    return list(zip(h, h[1:] + h[:1]))


class Fit(NamedTuple):
    """Retain raw cell losses for diagnostics. Unresolved RMS is None."""
    lines: list
    losses: list
    rms: Optional[float]


def score(rows, lines):
    """Guard against cancellation when the fitted line nearly matches f."""
    if not rows or len(rows) != len(lines):
        raise ValueError("supply one line per cell")
    losses = [c.loss(*line) for c, line in zip(rows, lines)]
    mse = fsum(losses) / len(rows)
    # The cross term is bounded by the sum of the two mean squares.
    # A negative cell loss also gives evidence of lost precision in the
    # moments. Use its magnitude as a warning, not a rigorous error bound.
    scale = fsum(abs(c.square) + (a*a + a*b + b*b)/3
                 for c, (a, b) in zip(rows, lines)) / len(rows)
    floor = max(32 * float_info.epsilon * scale, -min(losses))
    return Fit(lines, losses, sqrt(mse) if mse > floor else None)


def joint_lines(rows):
    """Fit a periodic line and independent cell offsets simultaneously.

    Each midpoint equals the cell mean. Slopes across the cells sum to
    zero so the underlying line closes. For equal widths, project the
    unconstrained slopes onto that constraint by subtracting their mean.
    """
    slopes = [12 * (c.first - c.mean/2) for c in rows]
    drift = fsum(slopes) / len(slopes)
    return [(c.mean - (s-drift)/2, c.mean + (s-drift)/2)
            for c, s in zip(rows, slopes)]


def experiment(profile, count=8, *, half_step=False, joint=False):
    """Compare four fits. By default the third fit freezes the line first."""
    if count < 2:
        raise ValueError("use at least two angular cells")
    finer = cells(profile, 2 * count)
    if half_step:
        finer = finer[1:] + finer[:1]
    rows = [a.join(b) for a, b in zip(finer[::2], finer[1::2])]
    share = sum(c.mean for c in rows) / count
    coarse = linear(rows)
    if joint:
        corrected = joint_lines(rows)
    else:
        corrected = []
        for c, (a, b) in zip(rows, coarse):
            offset = c.mean - (a + b) / 2
            corrected.append((a + offset, b + offset))
    return (score(rows, [(share, share)] * count), score(rows, coarse),
            score(rows, corrected), score(finer, linear(finer)))
