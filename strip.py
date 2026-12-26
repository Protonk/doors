"""Split the enclosing disk into sectors and measure room and gap areas exactly."""

from fractions import Fraction
from math import pi
from typing import NamedTuple

from doors import corners, enclosing_circle


class Wall(NamedTuple):
    """The line x = offset (axis 0) or y = offset (axis 1), relative to C."""
    axis: int
    offset: Fraction

    def point(self, direction):
        if self.offset == 0:  # A band starting at the center.
            return (Fraction(0), Fraction(0))
        t = self.offset / direction[self.axis]
        return (t * direction[0], t * direction[1])


class Band(NamedTuple):
    room: int
    inner: Wall
    outer: Wall


class Sector(NamedTuple):
    """Between consecutive corner rays, the order of walls cannot change."""
    start: tuple
    end: tuple
    bands: list  # Near to far, one per room hit.

    def pieces(self):
        """Partition the radial filling, stopping at the last room on the ray."""
        previous = Wall(0, 0)
        for band in self.bands:
            if band.inner.offset and band.inner != previous:
                kind = "between" if previous.offset else "before"
                yield kind, previous, band.inner
            yield "occupied", band.inner, band.outer
            previous = band.outer

    def area_to(self, wall):
        """Triangle bounded by the two rays and this wall."""
        x, y = wall.point(self.start)
        u, v = wall.point(self.end)
        return (x * v - y * u) / 2

    def areas(self):
        result = dict.fromkeys(("occupied", "before", "between"), Fraction(0))
        for kind, inner, outer in self.pieces():
            result[kind] += self.area_to(outer) - self.area_to(inner)
        return result


def _rays(rooms, center):
    # Normalize to |x| + |y| = 1 so coincident rays have identical keys.
    # Include the axes to split the seam and keep test rays off both axes.
    rays = {(1, 0), (0, 1), (-1, 0), (0, -1)}
    for x, y in corners(rooms):
        x, y = x - center[0], y - center[1]
        length = abs(x) + abs(y)
        if length:
            rays.add((x / length, y / length))
    # Counterclockwise distance around the diamond, starting due east.
    return sorted(rays, key=lambda p: 1 - p[0] if p[1] >= 0 else 3 + p[0])


def _bands(rooms, center, direction):
    """Intersect a ray with each square's x and y ranges, retaining the walls."""
    hits = []
    half = Fraction(1, 2)
    for i, room in enumerate(rooms, 1):
        enter = [(0, Wall(0, 0))]
        leave = []
        for axis, step in enumerate(direction):
            z = room[axis] - center[axis]
            a, b = (z - half, z + half) if step > 0 else (z + half, z - half)
            enter.append((a / step, Wall(axis, a)))
            leave.append((b / step, Wall(axis, b)))
        near, inner = max(enter)
        far, outer = min(leave)
        if near < far:
            hits.append((near, Band(i, inner, outer)))
    return [band for _, band in sorted(hits)]


class Strip:
    """Radial bands and their integrated areas in square units."""

    def __init__(self, rooms):
        self.center, self.r2 = enclosing_circle(rooms)
        self.sectors = []
        self.occupied = self.before = self.between = Fraction(0)
        rays = _rays(rooms, self.center)
        for a, b in zip(rays, rays[1:] + rays[:1]):
            direction = (a[0] + b[0], a[1] + b[1])
            bands = _bands(rooms, self.center, direction)
            sector = Sector(a, b, bands)
            self.sectors.append(sector)
            areas = sector.areas()
            self.occupied += areas["occupied"]
            self.before += areas["before"]
            self.between += areas["between"]

    @property
    def added(self):
        return self.before + self.between

    @property
    def disk_area(self):
        return pi * self.r2
