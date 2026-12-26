"""Walks, exact appraisals and measurements. Visit numbers start at one."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from typing import NamedTuple

from .reversal import destinations, interior_tail, path
from .walk import enclosing_circle, place

Q = ((0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (1, 2),
     (1, 3), (2, 3), (2, 2), (3, 2), (3, 1), (4, 1))


def _bits(values):
    bits = tuple(values)
    if not bits or set(bits) - {0, 1}:
        raise ValueError("expected one or more binary digits")
    return bits


def word(rooms, exit_room):
    """Convert centers and a specified exit to a checked Doors word."""
    points = [(0, -1), *rooms, exit_room]
    turns = []
    for a, b, c in zip(points, points[1:], points[2:]):
        turns.append("LR"[destinations(a, b).index(c)])
    result = "".join(turns)
    if path(result) != points:
        raise ValueError("walk must start at the origin facing north")
    return result


def hallway(values):
    """Return a door string. A one takes the left side of the hallway."""
    rooms = [(0, 0), (1, 0)]
    for j, bit in enumerate(_bits(values), 1):
        x, y = 2-2*bit, 2*j
        rooms.extend([(1, y-1), (x, y-1), (x, y), (1, y)])
    rooms.extend([(1, y+1), (2, y+1)])
    return word(rooms, (2, y+2))


def message(values):
    """Return the two-ended walk with one four-step detour per bit."""
    bits = _bits(values)
    rooms = list(Q)
    for j, bit in enumerate(bits):
        x, y = 4+2*j, 2*bit
        rooms.extend([(x, y), (x+1, y), (x+1, 1), (x+2, 1)])
    end = 2*len(bits)+7
    rooms.extend((end-x, y) for x, y in Q[-3::-1])
    return word(rooms, (end, -1))


def staircase(values):
    """A different encoder. Each three-column rise is one or three units."""
    rooms = [(0, 0)]
    for bit in _bits(values):
        for step in (1, 2*bit-1, 1):
            x, y = rooms[-1]
            rooms.extend([(x+1, y), (x+1, y+step)])
    x, y = rooms[-1]
    return word(rooms, (x+1, y))


def _row_ends(rooms):
    """Keep endpoints of each row, yielding transposed coordinates."""
    ends = {}
    for x, y in rooms:
        lo, hi = ends.get(y, (x, x))
        ends[y] = min(lo, x), max(hi, x)
    for y, (lo, hi) in ends.items():
        yield y, lo
        if hi != lo:
            yield y, hi


def _extremes(rooms):
    # Intermediate squares lie in the convex hull of the two ends.
    # Two passes restore the axes and also reduce tall hallways.
    return tuple(_row_ends(_row_ends(rooms)))


def appraise(rooms, omit=(), window=None):
    """One disk per visit. None denotes an empty obligation.

    A window is measured in visits, including omitted visits. Reverse the
    list of rooms before calling to use the other end in the same frame.
    """
    if window is None:
        window = len(rooms)
    if window < 1:
        raise ValueError("a window needs at least one visit")
    omit = set(omit)
    if not omit <= set(range(1, len(rooms)+1)):
        raise ValueError("omissions must be visit numbers")
    reports = []
    retained = []
    for k, p in enumerate(rooms, 1):
        if k > window and k-window not in omit:
            retained.pop(0)
        if k not in omit:
            retained.append(p)
        reports.append(enclosing_circle(_extremes(retained)) if retained else None)
    return tuple(reports)


class Travel(NamedTuple):
    distance: Fraction
    length: Fraction
    excess: Fraction


def travel(disks):
    """Exact net L1 displacement, total variation and their difference."""
    def l1(p, q):
        return sum(abs(x-y) for x, y in zip(p, q))

    centers = [c for c, _ in disks]
    distance = l1(centers[0], centers[-1])
    length = sum(l1(a, b) for a, b in zip(centers, centers[1:]))
    return Travel(distance, length, length-distance)


def samples(reports, offset=0):
    """Read the vertical channel at one of three phases in each detour."""
    if not 0 <= offset <= 2 or len(reports) < 26 or (len(reports)-22) % 4:
        raise ValueError("use a complete message history and offset 0, 1 or 2")
    return tuple(reports[12+offset+4*j][0][1] for j in range((len(reports)-22)//4))


def decode(heights):
    """Normalize exact heights from the omit-first instrument."""
    bits = tuple(2*(y-1) for y in heights)
    return tuple(map(int, _bits(bits)))


def bins(j):
    """Zero-based counter numbers, in row, column, diagonal order."""
    r, c = divmod(j, 8)
    return r, 8+c, 16+(r+c) % 8


def counters(bits):
    """Pool a 64-vector into the 24 integer totals."""
    if len(bits) != 64:
        raise ValueError("the instrument takes 64 contributions")
    counts = [0]*24
    for j, bit in enumerate(bits):
        for i in bins(j):
            counts[i] += bit
    return tuple(counts)


def candidates(counts):
    """Positive-counter screen. Exact under the at-most-two promise."""
    if len(counts) != 24:
        raise ValueError("expected 24 totals")
    return tuple(j for j in range(64) if all(counts[i] > 0 for i in bins(j)))


def signal(active):
    active = set(active)
    if not active <= set(range(64)):
        raise ValueError("cell indices range from 0 through 63")
    return tuple(int(j in active) for j in range(64))


def check_instrument():
    """Exhaust the promised domain, then invert one ambiguous reading."""
    @lru_cache(maxsize=None)
    def height(rooms):
        return enclosing_circle(rooms)[0][1]

    checked = 0
    for k in range(3):
        for s in combinations(range(64), k):
            bits = signal(s)
            rooms = place(message(bits))
            # Measure just the scheduled visits. A square already inside
            # the retained convex hull stays inside it at later arrivals.
            kept, start, heights = (), 1, []
            for j in range(len(bits)):
                visit = 13+4*j
                kept = _extremes(kept + tuple(rooms[start:visit]))
                heights.append(height(kept))
                start = visit
            recovered = decode(heights)
            if recovered != bits or candidates(counters(recovered)) != s:
                raise AssertionError(s)
            checked += 1
    totals = counters(signal((1, 10, 16)))
    matches = [s for s in combinations(candidates(totals), 3)
               if counters(signal(s)) == totals]
    return checked, matches


def forks(k):
    """Count free forks and equal-center forks at visit k, ignoring both gates.

    Normalize the first step east. This includes prefixes that could never
    legally exit, so absence of a tie also rules out ties for valid walks.
    """
    if k < 3:
        raise ValueError("the first step is fixed, so k must be at least 3")
    prefix = [(0, 0), (1, 0)]

    def visit():
        free = [p for p in destinations(*prefix[-2:]) if p not in prefix]
        if len(prefix) == k-1:
            if len(free) == 2:
                a, b = (enclosing_circle(prefix+[p])[0] for p in free)
                yield a == b
            return
        for p in free:
            prefix.append(p)
            yield from visit()
            prefix.pop()

    ties = list(visit())
    return len(ties), sum(ties)


def distinguishing_omissions(a, b):
    """All singleton omissions separating two ordered lists of rooms."""
    return {k for k in range(1, len(a)+1)
            if appraise(a, [k]) != appraise(b, [k])}


def obstruction():
    """Five paths of length 37 with no injective fixed omission policy."""
    paths = []
    for flip in (None, 0, 6):
        rooms = [(0, 0)]
        for j in range(9):
            x, y = (-1 if j == flip else 1), 2*j
            rooms.extend([(x, y), (x, y+1), (0, y+1), (0, y+2)])
        paths.append(word(rooms, (1, 18)))
    head = path(interior_tail(1))[1:37]
    for y in (8, 10):
        paths.append(word(head+[(6, y)], (5, y)))
    return tuple(paths)


def weights():
    """Repetition counts in the two stages of a 64-cell staircase."""
    first = tuple(range(1, 65))
    return first, tuple(i*i % 67 for i in first)


def pooled_walk(active):
    """Return the long staircase word and the two reporting visits."""
    bits = signal(active)
    expanded = []
    visits = []
    for stage in weights():
        for count, bit in zip(stage, bits):
            expanded.extend([bit]*count)
        visits.append(6*len(expanded)+1)
    return staircase(expanded), tuple(visits)


def recover_pair(first, total):
    """Decode two baseline-subtracted staircase heights, padding with zeros."""
    for a in range(65):
        b = first-a
        if a <= b <= 64 and (a == 0 or a < b):
            if a*a % 67 + b*b % 67 == total-first:
                return tuple(i-1 for i in (a, b) if i)
    raise ValueError("no support of size at most two")
