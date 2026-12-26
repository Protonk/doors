"""Two readings of a walk. Room indices are 1-based, with gates at 0 and n+1."""

from itertools import combinations
from math import fsum, sqrt
from typing import NamedTuple, Optional

from .walk import corners, enclosing_circle, place, squared_distance, valid_runs


def reverse(word):
    """Undo every turn, starting at the other end."""
    return word[::-1].translate(str.maketrans("LR", "RL"))


def destinations(previous, room):
    """Left and right neighbors, in that order."""
    x, y = room
    dx, dy = x - previous[0], y - previous[1]
    return (x-dy, y+dx), (x+dy, y-dx)


def path(word):
    """Entrance, rooms and exit in the original frame."""
    rooms = place(word)
    if rooms is None:
        raise ValueError("blocked door string")
    points = [(0, -1)] + rooms
    left, right = destinations(*points[-2:])
    points.append(left if word[-1] == "L" else right)
    return points


def register(point, points):
    """Take a point in the normalized reverse walk to the original frame."""
    (x, y), (u, v) = points[-2:]
    a, b = x-u, y-v  # image of north
    s, t = point
    return x + b*s + a*t, y - a*s + b*t


def classify(previous, room, occupied):
    """Use the past only, even if one free destination is a dead end."""
    free = sum(p not in occupied for p in destinations(previous, room))
    return ("failure", "compulsion", "choice")[free]


def decisions(points):
    """One classification per room, including the turn through the exit."""
    occupied = {points[0]}
    result = []
    for prev, room in zip(points, points[1:-1]):
        occupied.add(room)
        result.append(classify(prev, room, occupied))
    return tuple(result)


class Contact(NamedTuple):
    i: int
    j: int
    active: bool


def contacts(points):
    """Non-passage adjacencies. Active edges are parallel to the later turn's step."""
    seen = {}
    first_horizontal = points[1][1] == points[2][1]
    for j, (x, y) in enumerate(points):
        for p in ((x-1, y), (x+1, y), (x, y-1), (x, y+1)):
            i = seen.get(p)
            if i is None or j == i+1 or (i == 0 and j == len(points)-1):
                continue
            # Odd-numbered rooms step along the first room's outgoing axis.
            # This also works on a registered reverse path.
            horizontal = first_horizontal if j % 2 else not first_horizontal
            yield Contact(i, j, (p[1] == y) == horizontal)
        seen[x, y] = j


def history(rooms, cache=None):
    """Exact prefix disks in the supplied frame. Exclude both gates.

    A census can share prefixes across walks. Keys must include coordinates,
    since a translation or rotation would change the reported centers.
    """
    result = []
    for k in range(1, len(rooms)+1):
        prefix = tuple(rooms[:k])
        if cache is not None and prefix in cache:
            circle = cache[prefix]
        else:
            if result and all(squared_distance(p, result[-1][0]) <= result[-1][1]
                              for p in corners([prefix[-1]])):
                circle = result[-1]
            else:
                circle = enclosing_circle(prefix)
            if cache is not None:
                cache[prefix] = circle
        result.append(circle)
    return tuple(result)


class Summary(NamedTuple):
    revisions: tuple
    first_center: int
    last_departure: Optional[int]
    established: int
    travel: float


def summarize(disks):
    """Count changes after the first observation. Only travel uses floats."""
    final = disks[-1][0]
    first = next(k for k, (c, _) in enumerate(disks, 1) if c == final)
    changes = []
    departure = None
    distances = []
    for k, ((a, r), (b, s)) in enumerate(zip(disks, disks[1:]), 2):
        if r != s:
            changes.append(k)
            distances.append(sqrt(squared_distance(a, b)))
        if a == final and b != final:
            departure = k
    return Summary(tuple(changes), first, departure, changes[-1] if changes else 1,
                   fsum(distances))


class Support(NamedTuple):
    rooms: tuple
    corners: tuple


def supports(rooms, disk):
    """All minimal corner certificates for the given smallest enclosing circle."""
    center, r2 = disk
    rim = []
    for i, room in enumerate(rooms, 1):
        for p in corners([room]):
            if squared_distance(p, center) == r2:
                rim.append((i, p))

    def cross(p, q):
        return ((p[0]-center[0]) * (q[1]-center[1])
                - (p[1]-center[1]) * (q[0]-center[0]))

    for (i, p), (j, q) in combinations(rim, 2):
        if cross(p, q) == 0:  # distinct collinear rim points are antipodal
            yield Support(tuple(sorted({i, j})), (p, q))
    for (i, p), (j, q), (k, r) in combinations(rim, 3):
        signs = cross(p, q), cross(q, r), cross(r, p)
        if min(signs) > 0 or max(signs) < 0:
            yield Support(tuple(sorted({i, j, k})), (p, q, r))


def alternative(prefix, disk, n=None):
    """Find a legal completion changing a proposed final disk, or return None.

    prefix includes the entrance and ends at the current room, before its turn.
    Without a horizon any free turn can be the exit. Stop at the first escape.
    """
    points = list(prefix)
    occupied = set(points)

    def visit():
        free = [p for p in destinations(*points[-2:]) if p not in occupied]
        if not free:
            return None
        if n is None or len(points) == n+1:
            if enclosing_circle(points[1:]) != disk:
                return points + [free[0]]
            if n is not None:
                return None
        for p in free:
            points.append(p)
            occupied.add(p)
            witness = visit()
            if witness is not None:
                return witness
            occupied.remove(points.pop())
        return None

    return visit()


def knowledge(points, disks, *, known_length=True):
    """Earliest arrival forcing the final circle, allowing all legal exits.

    With no horizon, the walk may stop immediately. A certificate may never
    be available before the actual exit is announced.
    """
    n = len(disks)
    start = 1 if known_length else summarize(disks).established
    # Once the alternative set is empty it stays empty. Test late prefixes
    # first to avoid enumerating an entire tree when the answer comes late.
    for k in range(n, start-1, -1):
        if alternative(points[:k+1], disks[-1], n if known_length else None):
            return k+1 if k < n else None
    return start


class Reading(NamedTuple):
    turns: tuple
    geometry: Summary
    prediction: int

    @property
    def certified(self):
        """First time the current answer is known to be permanent."""
        return max(self.prediction, self.geometry.established)


def census(n, cache=None):
    """All n-turn readings. Group possible final disks by observed prefix.

    At room k only k-1 turns are known. None in the dictionary means at
    least two different final disks remain possible at this prefix.
    """
    if n < 1:
        raise ValueError("a walk needs at least one room")
    if cache is None:
        cache = {}
    forced = {}
    data = {}
    for word, rooms in valid_runs(n):
        disks = history(rooms, cache)
        data[word] = decisions(path(word)), summarize(disks)
        for i in range(n):
            prefix = word[:i]
            if forced.setdefault(prefix, disks[-1]) != disks[-1]:
                forced[prefix] = None
    result = {}
    for word, (turns, geometry) in data.items():
        k = next(i+1 for i in range(n) if forced[word[:i]] is not None)
        result[word] = Reading(turns, geometry, k)
    return result


def interior_tail(k):
    """A diameter first, then k sweeps inside its disk. See docs/REVERSAL.md."""
    if k < 1:
        raise ValueError("use a positive number of sweeps")
    head = "EN"*(12*k) + "WN" + "WS"*(6*k)
    sweep = "WNWN" + "EN"*(3*k) + "WN" + "WS"*(3*k)
    steps = head + sweep*k + "W"  # includes the exit
    right = {"NE", "ES", "SW", "WN"}
    return "".join("R" if a+b in right else "L" for a, b in zip("N"+steps, steps))


def matching_walks(limit, *, exceptions_only=False):
    """Walks with equal decision sequences, optionally excluding turn symmetries.

    Join two independently walked ends. Global reflection lets us fix the
    first letter to L and normalize the second half before considering
    both signs when joining. Return one orientation per reflection pair.
    """
    def halves(k):
        occupied = {(0, -1), (0, 0)}

        def grow(prev, here, word, bits):
            free = [(turn, p) for turn, p in zip("LR", destinations(prev, here))
                    if p not in occupied]
            if not free:
                return
            # Also compare the next room, whose availability is already known.
            bits = 2*bits + (len(free) == 1)
            if len(word) == k:
                yield word, bits
                return
            for turn, p in free:
                if not word and turn == "R":
                    continue
                occupied.add(p)
                yield from grow(here, p, word+turn, bits)
                occupied.remove(p)

        yield from grow((0, -1), (0, 0), "", 0)

    if limit >= 1 and not exceptions_only:
        yield "L"
    for k in range(1, limit//2+1):
        groups = {}
        for word, bits in halves(k):
            groups.setdefault(bits, []).append(word)
        middles = ("", "L", "R") if 2*k < limit else ("",)
        for words in groups.values():
            for a in words:
                for b in words:
                    for tail in (b[::-1], reverse(b)):
                        for middle in middles:
                            w = a + middle + tail
                            if exceptions_only and (w == w[::-1] or w == reverse(w)):
                                continue
                            if place(w) is None:
                                continue
                            p = path(w)
                            if decisions(p) == decisions(p[::-1]):
                                yield w
