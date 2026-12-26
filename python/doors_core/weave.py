"""Draw a radial target using one alternating horizontal/vertical walk."""

from fractions import Fraction
from math import atan2, isqrt, log, log2, pi, sqrt, tau
from sys import float_info
from typing import NamedTuple, Optional

from .solid import solid_plan
from .targets import mitchell
from .walk import place


def target_value(target, angle):
    """Allow roundoff at the endpoints of a unit-scale target."""
    g = target(angle)
    tolerance = 16 * float_info.epsilon
    if not -tolerance <= g <= 1 + tolerance:
        raise ValueError(f"target at {angle} turns must be in [0, 1], got {g}")
    return min(1, max(0, g))


def layout(b):
    """Odd slab height b. The two central transfers fix the enclosing circle."""
    if b < 7 or b % 2 == 0:
        raise ValueError("use an odd slab height of at least 7")
    w = b*b + 3
    r2 = (w + 2)**2 + Fraction((2*b - 1)**2, 4)

    def reach(j):
        if j in (-1, 0):
            return w
        height = (abs(j + 1) + 1)*b + 1
        return 4 * (isqrt(w*w - height*height) // 4)

    rows = [(j, -reach(j-1), reach(j)) for j in range(1-b, b-1)]
    return r2, rows


def span(j, b, uniform):
    """Bottom row and height. Move just one join, leaving both rim contacts fixed."""
    shift = 2*(b//4) if uniform else 0
    bottom = j*b + (shift if j == 0 else 0)
    stop = (j+1)*b + (shift if j == -1 else 0)
    return bottom, stop-bottom


def counts(b, rows, *, uniform=False):
    """All-short length, all-tall length and largest cost of raising one block."""
    blocks = sum((right-left)//4 for _, left, right in rows)
    # The two changed transfer lengths cancel in the all-short count.
    low = 8*blocks + 2*b*(len(rows)-1) - 2
    high = low
    largest = 0
    for j, left, right in rows:
        _, height = span(j, b, uniform)
        step = 4*(height-3)
        high += step * ((right-left)//4)
        largest = max(largest, step)
    return low, high, largest


def block(x, y, height):
    """Up two columns and down two more. Enter from below and leave downward."""
    for i in range(height):
        yield x + i%2, y+i
        yield x + 1 - i%2, y+i
    yield x+1, y+height
    yield x+2, y+height
    for i in reversed(range(height)):
        yield x + 2 + i%2, y+i
        yield x + 3 - i%2, y+i


def slab(j, left, right, bottom, height, tall, last):
    """Local coordinates before reflecting every other slab."""
    y = bottom + 1
    for x in range(left, right, 4):
        if x > left:
            yield x-1, y-1
            yield x, y-1
        yield from block(x, y, height-2 if (j, x) in tall else 1)
    if not last:
        # Climb in the two spare columns outside the slab and turn back in.
        yield right-1, y-1
        yield right, y-1
        for i in range(height-1):
            yield right + i%2, y+i
            yield right + 1 - i%2, y+i
        yield right, y+height-1
        yield right-1, y+height-1


class Plan(NamedTuple):
    """The block choices and threshold before allocating any rooms."""
    b: int
    n: Optional[int]
    uniform: bool
    tall: set
    threshold: float

    def build(self):
        r2, rows = layout(self.b)
        rooms = []
        for j, left, right in rows:
            bottom, height = span(j, self.b, self.uniform)
            for x, y in slab(j, left, right, bottom, height, self.tall, j == self.b-2):
                rooms.append((x if j%2 == 0 else -x-1, y))
        if self.n is not None:
            del rooms[self.n:]
        return rooms, r2


def plan(b, target=mitchell, n=None, *, uniform=False):
    """Rank centers and find the threshold closest to zero for this prefix."""
    r2, rows = layout(b)
    margins = {}
    for j, left, right in rows:
        bottom, height = span(j, b, uniform)
        for x in range(left, right, 4):
            u = x+2 if j%2 == 0 else -x-2
            v = bottom + (height-1)//2
            angle = (atan2(v, u) % tau) / tau
            depth = (u*u + v*v) / float(r2)
            g = target_value(target, angle)
            # A threshold on radial distance moves the inner boundary
            # without increasing its modulus of continuity.
            margins[j, x] = sqrt(depth) - sqrt(1-g) if uniform else g - depth

    if n is None:
        tall = {key for key, d in margins.items() if d >= 0}
        return Plan(b, n, uniform, tall, 0.)

    low, high, _ = counts(b, rows, uniform=uniform)
    if not low <= n <= high:
        raise ValueError(f"height {b} supports {low} to {high} rooms")
    tall = set()
    length = low
    # Any threshold between the first excluded and last included margins
    # works. Ties retain slab and column order, including at the cutoff.
    threshold = 0.
    for key in sorted(margins, key=margins.get, reverse=True):
        if length >= n:
            threshold = max(threshold, margins[key])
            break
        tall.add(key)
        threshold = min(0., margins[key])
        _, height = span(key[0], b, uniform)
        length += 4*(height-3)
    return Plan(b, n, uniform, tall, threshold)


def weave(b, target=mitchell, n=None, *, uniform=False):
    """Return room centers (x+1/2, y) as integer pairs (x, y), and exact R².

    Uniform mode moves the central join and paints from the rim inward.
    """
    return plan(b, target, n, uniform=uniform).build()


def default_height(n, target=mitchell, mean=None, *, uniform=False):
    """Choose a feasible slab height so the target area is close to n."""
    if mean is None:
        if target is not mitchell:
            raise ValueError("supply the mean of your target")
        m = 1/log(2) - 1
        mean = (1.5 - 1/log(2)) / (log2(1+m) - m)
    if not 0 <= mean <= 1 or (not uniform and mean == 0):
        raise ValueError("mean must be in [0, 1], with zero only in uniform mode")
    best = None
    b = 7
    while True:
        r2, rows = layout(b)
        low, high, _ = counts(b, rows, uniform=uniform)
        if low > n:
            break
        if n <= high:
            candidate = (abs(n - mean*pi*r2) if mean else n - low, b)
            if best is not None and candidate >= best:
                break
            best = candidate
        b += 2
    if best is None:
        raise ValueError("no slab height fits this length")
    return best[1]


def neighbor_plans(n, target=mitchell, mean=None):
    """Uniform layouts at the default height and feasible adjacent odd heights."""
    base = default_height(n, target, mean, uniform=True)
    for b in (base, base-2, base+2):
        if b < 7:
            continue
        _, rows = layout(b)
        low, high, _ = counts(b, rows, uniform=True)
        if low <= n <= high:
            yield plan(b, target, n, uniform=True)


def smallest_shift(plans):
    """Minimize the inner radius shift, keeping the first plan on ties."""
    return min(plans, key=lambda p: abs(p.threshold))


def at_length(n, target=mitchell, mean=None, *, uniform=False, neighbors=False):
    """Build exactly n rooms. An explicit mean of 1 declares the solid target.

    A continuous [0,1] target of mean 1 is identically 1. In that case
    no target evaluations, slab heights or neighbor comparisons are needed.
    Use weave() or plan() to study a particular slab layout directly.
    """
    if neighbors and not uniform:
        raise ValueError("the neighboring radius comparison uses uniform=True")
    if mean == 1:
        return solid_plan(n).build()
    if neighbors:
        return smallest_shift(neighbor_plans(n, target, mean)).build()
    b = default_height(n, target, mean, uniform=uniform)
    return weave(b, target, n, uniform=uniform)


def word(rooms):
    """Translate to the Doors convention. A prefix can take either free exit."""
    visited = set(rooms)
    dx, dy = 0, 1
    turns = []
    for (x, y), (u, v) in zip(rooms, rooms[1:]):
        step = u-x, v-y
        if step == (-dy, dx):
            turns.append("L")
        elif step == (dy, -dx):
            turns.append("R")
        else:
            raise ValueError("expected a unit step with a right-angle turn")
        dx, dy = step
    x, y = rooms[-1]
    for door, end in [("L", (x-dy, y+dx)), ("R", (x+dy, y-dx))]:
        if end not in visited and end != (rooms[0][0], rooms[0][1]-1):
            return "".join(turns) + door
    raise ValueError("blocked exit")


def check(rooms):
    doors = word(rooms)
    x0, y0 = rooms[0]
    actual = place(doors)
    if actual is None or any((x-x0, y-y0) != p for (x, y), p in zip(rooms, actual)):
        raise ValueError("invalid walk")
    return doors
