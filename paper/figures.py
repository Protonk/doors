"""Registered drawings for the article, using the reference walk and exact disks."""
from math import sqrt

from reportlab.graphics.shapes import Circle, Drawing, Line, PolyLine, Rect, String
from reportlab.lib.colors import HexColor, white

from python.doors_core.reversal import history, path
from python.doors_core.walk import corners, squared_distance
from python.doors_core.certificates import flagship_word

WIDTH = 462
INK, TEAL, RED = map(HexColor, ("#173339", "#007369", "#bd4225"))
FILL, EDGE, NEW = map(HexColor, ("#e4efed", "#92aba8", "#facdb7"))


def route(d, rooms, xy, step, emphasis):
    for i, room in enumerate(rooms, 1):
        x, y = xy(room)
        d.add(Rect(x-step/2, y-step/2, step, step, strokeWidth=.52,
                   strokeColor=EDGE, fillColor=NEW if i in emphasis else FILL))
    d.add(PolyLine([z for r in rooms for z in xy(r)], strokeColor=INK,
                   strokeWidth=1.35, strokeLineJoin=1, fillColor=None))
    for i in emphasis:
        d.add(Circle(*xy(rooms[i-1]), 2.3, fillColor=RED, strokeColor=white, strokeWidth=.55))


def pair(fork):
    d = Drawing(WIDTH, 224)
    words = ["LLRLR", "LLRRL"] if fork else [flagship_word([b]) for b in (0, 1)]
    rows = [path(w)[1:6 if fork else 43] for w in words]
    center, r2 = history(rows[0])[-1]
    if not fork:
        assert history(rows[1])[-1] == (center, r2)
    radius = 95
    step = radius / sqrt(r2)
    for k, rooms in enumerate(rows):
        x, y = WIDTH*(1+2*k)/4, 122

        def xy(p):
            return (x + float(p[0]-center[0])*step, y + float(p[1]-center[1])*step)

        route(d, rooms, xy, step, [5] if fork else [41, 42])
        d.add(Circle(x, y, radius, strokeWidth=1.2, strokeColor=INK, fillColor=None))
        for c in corners(rooms):
            dist = squared_distance(c, center)
            assert dist <= r2
            if dist == r2:
                optional = c in corners(rooms[-1:])
                color = RED if optional else TEAL
                d.add(Line(x, y, *xy(c), strokeColor=color, strokeWidth=1.05,
                           strokeDashArray=[3, 2]))
                d.add(Circle(*xy(c), 3.8, fillColor=color, strokeColor=white, strokeWidth=.9))
        d.add(Circle(x, y, 2.2, fillColor=INK, strokeColor=white, strokeWidth=.75))
        label = words[k] if fork else f"B({k})"
        d.add(String(x, 5, label, fontName="Courier-Bold", fontSize=11,
                     fillColor=INK, textAnchor="middle"))
    return d


def whole():
    rooms = path(flagship_word([1, 0, 1]))[1:-1]
    writes = [42, 70, 98]
    d = Drawing(WIDTH, 148)
    step = 13.5

    def xy(p):
        return WIDTH/2 + (p[0]-15)*step, 9+(p[1]+2)*step

    route(d, rooms, xy, step, writes)
    for i in writes:
        x, y = xy(rooms[i-1])
        d.add(Line(x, y+3, x, 132, strokeColor=RED, strokeWidth=.85, strokeDashArray=[2, 2]))
        d.add(String(x, 136, str(i), textAnchor="middle", fontName="Helvetica-Bold",
                     fillColor=RED, fontSize=10))
    return d


def figures():
    return {"fork": pair(True), "contact": pair(False), "whole": whole()}
