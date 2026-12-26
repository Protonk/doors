"""Plot occupied thickness and signed errors over one turn."""

import argparse
from math import ceil, fsum, isclose, tau

from examples import output_path
from doors_core.fit import experiment, intervals
from doors_core.strip import Strip
from doors_core.thickness import profile, value
from examples.unroll import COLORS, select_run, text

PURPLE = COLORS["occupied"]
PALETTE = ["#575570", "#017978", "#c65616", "#304fb5"]
LEFT, WIDTH = 245, 900


def rms_label(fit):
    if fit.rms is None:
        return "below numerical resolution"
    return f"{fit.rms:.6f}" if fit.rms >= 1e-5 else f"{fit.rms:.4g}"


def improvement(fit, baseline, digits):
    if fit.rms is None or baseline.rms is None:
        return "—"
    removed = 1 - (fit.rms / baseline.rms)**2
    if removed >= 1 - .005 * 10**(-digits):
        return f">{1 - .01 * 10**(-digits):.{digits}%}"
    return f"{removed:.{digits}%}"


def summary(name, fit, baseline):
    if fit.rms is None:
        return f"{name:<16} RMS {rms_label(fit)}"
    i = fit.losses.index(max(fit.losses))
    step = 360 / len(fit.lines)
    interval = f"{i*step:g}°–{(i+1)*step:g}°"
    removed = improvement(fit, baseline, 2)
    return (f"{name:<16} {rms_label(fit):>8} {removed:>10} {interval:>18} "
            f"{max(fit.losses)/fsum(fit.losses):13.2%}")


def traces(p, lines):
    """Split at all breaks, so a jump never appears as a diagonal segment."""
    actual, predicted, errors = [], [], []
    for i, lo, hi, ab in intervals(p, len(lines)):
        a, b = lines[i]
        steps = max(8, ceil(WIDTH * (hi - lo) / tau))
        ys, fit = [], []
        for j in range(steps + 1):
            theta = lo + (hi - lo) * j / steps
            x = theta / tau
            ys.append((x, value(ab, theta)))
            fit.append((x, a + (b-a) * (x * len(lines) - i)))
        actual.append(ys)
        predicted.append([fit[0], fit[-1]])
        errors.append([(x, y-z) for (x, y), (_, z) in zip(ys, fit)])
    return actual, predicted, errors


def path(pieces, zero, scale, color, width=2):
    data = "".join("M" + " ".join(f"{LEFT+WIDTH*x:.2f},{zero-scale*y:.2f}" for x, y in points)
                   for points in pieces)
    return f'<path d="{data}" stroke="{color}" stroke-width="{width}" fill="none"/>'


def grid(zero, scale, ticks, divisions):
    out = []
    for i in range(divisions + 1):
        x = LEFT + WIDTH * i / divisions
        out.append(f'<path d="M{x} {zero-scale*ticks[-1]}V{zero-scale*ticks[0]}" stroke="#e5e3ed"/>')
    for y in ticks:
        h = zero - scale*y
        stroke = "#898699" if y == 0 else "#e5e3ed"
        out.append(f'<path d="M{LEFT} {h}h{WIDTH}" stroke="{stroke}"/>')
        out.append(text(LEFT-10, h+5, f"{y:g}", 14, "end"))
    return "".join(out)


def svg(p, fits, names, caption):
    k = len(fits[1].lines)
    series = [traces(p, f.lines) for f in fits]
    low = min(0, min(min(line) for f in fits[1:3] for line in f.lines))
    high = max(1, max(max(line) for f in fits[1:3] for line in f.lines))
    scale = 205 / (high - low)
    zero = 145 + scale*high
    peak = max(abs(y) for _, _, pieces in series for piece in pieces for _, y in piece)
    bound = max(.1, ceil(10*peak) / 10)
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="1080" '
        'viewBox="0 0 1200 1080" font-family="Helvetica, Arial, sans-serif">',
        f'<title>Angular thickness and approximation error · {caption}</title>',
        '<rect width="100%" height="100%" fill="white"/>',
        text(50, 48, "Approximating angular thickness", 31, "start", weight=700),
        text(50, 83, caption, 18, "start"),
        text(50, 158, "Thickness", 21, "start", weight=700),
        text(50, 196, "Rooms", 17, "start", PURPLE, 700),
        text(50, 225, names[1], 17, "start", PALETTE[1], 700),
        text(50, 254, names[2], 17, "start", PALETTE[2], 700),
        grid(zero, scale, [0, .5, 1], min(k, 32)),
        path(series[0][0], zero, scale, PURPLE, 3.5),
        path(series[1][1], zero, scale, PALETTE[1]),
        path(series[2][1], zero, scale, PALETTE[2]),
        text(50, 406, "Signed error", 23, "start", weight=700),
        text(LEFT, 406, "Thickness minus estimate   ·   Same scale in all four rows", 17, "start"),
        text(1145, 406, "Shading marks peak interval MSE", 16, "end"),
    ]
    for j, fit in enumerate(fits):
        y = 500 + 147*j
        width = WIDTH / len(fit.lines)
        if fit.rms is not None:
            worst = max(fit.losses)
            for i, loss in enumerate(fit.losses):
                if isclose(loss, worst):
                    out.append(f'<rect x="{LEFT+i*width}" y="{y-59}" width="{width}" height="118" fill="#fff1cc"/>')
        out.extend([
            grid(y, 59/bound, [-bound, 0, bound], min(len(fit.lines), 32)),
            path(series[j][2], y, 59/bound, PALETTE[j], 2.5),
            text(50, y-20, names[j], 18, "start", PALETTE[j], 700),
        ])
        if fit.rms is None:
            out.append(text(50, y+9, "RMS below resolution", 15, "start"))
            continue
        out.append(text(50, y+9, f"RMS   {rms_label(fit)}", 17, "start"))
        if j and fits[0].rms is not None:
            removed = improvement(fit, fits[0], 1)
            out.append(text(50, y+35, f"{removed} less MSE", 15, "start"))
    for i in range(9):
        out.append(text(LEFT + WIDTH*i/8, 1028, f"{45*i}°", 16))
    out.append(text(LEFT + WIDTH/2, 1062, "Angle from the right, counterclockwise", 16))
    return "\n".join(out + ["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--knots", type=int, default=8, help="coarse knot count (default 8)")
    parser.add_argument("--joint", action="store_true",
                        help="fit the periodic line and offsets together")
    args, rooms, caption, name = select_run(parser)
    k = args.knots
    if k < 2:
        parser.error("use at least two knots")
    p = profile(Strip(rooms))
    fits = experiment(p, k, joint=args.joint)
    table = f"Joint {k} + {k}" if args.joint else f"{k} + {k} offsets"
    names = ["Share", f"{k} knots", table, f"{2*k} knots"]
    suffix = "-joint" if args.joint else ""
    output = output_path(f"run-{name}-fit-{k}{suffix}.svg")
    output.write_text(svg(p, fits, names, caption), encoding="utf-8")
    print(caption, " ", output)
    print("Estimate            RMS    MSE removed    A worst interval  Fraction of remaining MSE")
    for name, fit in zip(names, fits):
        print(summary(name, fit, fits[0]))


if __name__ == "__main__":
    main()
