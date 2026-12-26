"""Enumerate small walks and compare their geometry and fits."""

from collections import Counter, defaultdict
from math import sqrt

from .fit import cells, experiment, score
from .strip import Strip
from .targets import chords
from .thickness import has_jump, profile
from .walk import valid_runs


def groups(n):
    """Group by exact D². Retain the door string, including the exit, for every run."""
    by_diameter = defaultdict(list)
    for doors, rooms in valid_runs(n):
        strip = Strip(rooms)
        by_diameter[4 * strip.r2].append((strip.added, strip.before, doors))
    return by_diameter


def catalog(n):
    """Group by thickness on open sectors, keeping all door strings."""
    runs = defaultdict(list)
    for word, rooms in valid_runs(n):
        runs[profile(Strip(rooms))].append(word)
    return runs


def wins(runs, count=8, *, half_step=False, joint=False):
    """Compare equally many stored numbers, weighting each valid string once."""
    counts = Counter()
    for p, words in runs.items():
        _, _, table, finer = experiment(p, count, half_step=half_step, joint=joint)
        if table.rms is None or finer.rms is None:
            winner = "unresolved"
        else:
            diff = table.rms - finer.rms
            winner = "tie" if abs(diff) < 1e-10 else "table" if diff < 0 else "finer"
        counts[winner, has_jump(p)] += len(words)
    return counts


def nearest(runs, target, steps=128):
    """Return RMS, a door string, mean bias and centered RMS for the best match."""
    lines = chords(target, steps)
    best = None
    for p, words in runs.items():
        rows = cells(p, steps)
        rms = score(rows, lines).rms
        if rms is None:
            raise ArithmeticError("cannot rank matches with RMS below numerical resolution")
        bias = sum(c.mean - (a+b)/2 for c, (a, b) in zip(rows, lines)) / steps
        shape = sqrt(max(0., rms**2 - bias**2))
        if best is None or rms < best[0] - 1e-12:
            best = rms, words[0], bias, shape
    return best
