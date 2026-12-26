"""Draw a radial target using one alternating horizontal/vertical walk."""

from fractions import Fraction
from math import atan2, isqrt, log, log2, pi, tau

from search import mitchell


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


def counts(b, rows):
    """All-short length, all-tall length and cost of raising one block."""
    blocks = sum((right-left)//4 for _, left, right in rows)
    low = 8*blocks + 2*b*(len(rows)-1) - 2
    step = 4*(b-3)
    return low, low + blocks*step, step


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


def slab(j, left, right, b, tall, last):
    """Local coordinates before reflecting every other slab."""
    y = j*b + 1
    for x in range(left, right, 4):
        if x > left:
            yield x-1, y-1
            yield x, y-1
        yield from block(x, y, b-2 if (j, x) in tall else 1)
    if not last:
        # Climb in the two spare columns outside the slab and turn back in.
        yield right-1, y-1
        yield right, y-1
        for i in range(b-1):
            yield right + i%2, y+i
            yield right + 1 - i%2, y+i
        yield right, y+b-1
        yield right-1, y+b-1


def weave(b, target=mitchell, n=None):
    """Return room centers (x+1/2, y) as integer pairs (x, y), and exact R²."""
    r2, rows = layout(b)
    margins = {}
    for j, left, right in rows:
        for x in range(left, right, 4):
            u = x+2 if j%2 == 0 else -x-2
            v = j*b + (b-1)//2
            angle = (atan2(v, u) % tau) / tau
            margins[j, x] = target(angle) - (u*u + v*v) / float(r2)

    if n is None:
        tall = {key for key, d in margins.items() if d >= 0}
    else:
        low, high, step = counts(b, rows)
        if not low <= n <= high:
            raise ValueError(f"height {b} supports {low} to {high} rooms")
        k = (n-low + step-1)//step
        tall = set(sorted(margins, key=margins.get, reverse=True)[:k])

    rooms = []
    for j, left, right in rows:
        for x, y in slab(j, left, right, b, tall, j == b-2):
            rooms.append((x if j%2 == 0 else -x-1, y))
    if n is not None:
        del rooms[n:]
    return rooms, r2


def at_length(n, target=mitchell, mean=None):
    """For large n, choose a slab height so the target area is close to n."""
    if mean is None:
        if target is not mitchell:
            raise ValueError("supply the mean of your target")
        m = 1/log(2) - 1
        mean = (1.5 - 1/log(2)) / (log2(1+m) - m)
    if not 0 < mean <= 1:
        raise ValueError("mean must be in (0, 1]")
    best = None
    b = 7
    while True:
        r2, rows = layout(b)
        low, high, _ = counts(b, rows)
        if low > n:
            break
        if n <= high:
            candidate = (abs(n - mean*pi*r2), b)
            if best is not None and candidate >= best:
                break
            best = candidate
        b += 2
    if best is None:
        raise ValueError("no slab height fits this length")
    return weave(best[1], target, n)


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
