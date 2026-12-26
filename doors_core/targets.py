"""Angular targets expressed in turns."""

from math import log, log2


def mitchell(x):
    """Logarithm minus its endpoint chord, scaled to unit peak."""
    peak = 1 / log(2) - 1
    return (log2(1 + x) - x) / (log2(1 + peak) - peak)


def chords(target, steps):
    if steps < 1:
        raise ValueError("use a positive number of target segments")
    ys = [target(i / steps) for i in range(steps + 1)]
    return list(zip(ys, ys[1:]))
