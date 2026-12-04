"""Render the geometry of the four-dimensional toric code used in Sec. 2.

(a) Qubits sit on faces. The X check on an edge acts on its six incident faces
    (two in each of the three coordinate planes through the edge); the Z check
    on a cube acts on its six boundary faces. The fourth axis is drawn obliquely.
(b) Flipping faces with Z_f violates the X checks on the boundary of the flipped
    set, so legal syndromes are closed edge loops. Their Gibbs weight
    e^{-w|s|} = (tanh K)^{|s|} is the high-temperature expansion weight of the
    auxiliary Ising model at K = artanh(e^{-w}).
(c) A coordinate logical membrane on one periodic plane: a disc has boundary
    4r, a strip wrapping one period has two winding boundary loops of total
    length 2L, and the full plane has no boundary (a logical operator).
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
import numpy as np
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Polygon, Rectangle

from figure_style import INK, MUTED, BLUE, configure, save_pdf

RED = "#B03A2E"
FLIP = "#9DB7CE"
GRID = "#B9C6D3"
FIN = {2: ("#C9D9EA", "#5E7FA3"), 3: ("#CFE6E0", "#4D8F7F"), 4: ("#DDD6EC", "#7A68A6")}


def arrow(ax, p, q, color=INK, lw=0.7, ms=6, style="-|>"):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=ms, color=color,
                                 lw=lw, shrinkA=0, shrinkB=0, zorder=6))


def panel_label(ax, x, y, text):
    ax.text(x, y, text, ha="left", va="top", fontsize=7.0, fontweight="bold", color=BLUE)


def edge_star(ax, o):
    o = np.asarray(o)
    e1 = np.array([0.60, 0.0])
    proj = {2: np.array([0.0, 0.40]), 3: np.array([0.30, 0.22]),
            4: np.array([0.24, -0.25])}
    order = [(-2, 1), (-3, 1), (4, 1), (-4, 1), (3, 1), (2, 1)]
    for signed, _ in order:
        j, s = abs(signed), np.sign(signed)
        v = s * proj[j]
        fill, edge = FIN[j]
        ax.add_patch(Polygon([o, o + e1, o + e1 + v, o + v], closed=True, facecolor=fill,
                             edgecolor=edge, lw=0.6, alpha=0.85, zorder=2))
    ax.plot(*zip(o, o + e1), color=RED, lw=2.0, solid_capstyle="round", zorder=5)
    for p in (o, o + e1):
        ax.plot(*p, marker="o", ms=2.4, color=RED, zorder=6)
    ax.text(*(o + e1 / 2 + np.array([0.0, -0.07])), "$e$", ha="center", va="top",
            fontsize=7, color=RED, zorder=7)


def cube(ax, o):
    o = np.asarray(o)
    a, b, c = np.array([0.40, 0.0]), np.array([0.0, 0.40]), np.array([0.22, 0.16])
    faces = [(o, a, b), (o + c, a, b), (o, a, c), (o + b, a, c), (o, b, c), (o + a, b, c)]
    for k, (p, u, v) in enumerate(faces):
        hl = k == 0
        ax.add_patch(Polygon([p, p + u, p + u + v, p + v], closed=True,
                             facecolor=FLIP if hl else "#EAF2F8",
                             edgecolor="#5E7FA3", lw=0.6, alpha=0.95 if hl else 0.55,
                             zorder=3 if hl else 2))
    return o + (a + b) / 2


def axes_glyph(ax, o):
    o = np.asarray(o)
    vec = {1: (0.15, 0.0), 2: (0.0, 0.15), 3: (0.11, 0.08), 4: (0.09, -0.095)}
    for k, v in vec.items():
        q = o + np.array(v)
        arrow(ax, o, q, color=MUTED, lw=0.6, ms=4.5)
        d = np.array(v) / np.hypot(*v) * 0.045
        ax.text(*(q + d), str(k), ha="center", va="center", fontsize=5.6, color=MUTED)


def grid_cells(ax, x0, y0, nx, ny, h, dashed=False):
    for i in range(nx + 1):
        ax.plot([x0 + i * h] * 2, [y0, y0 + ny * h], color=GRID, lw=0.45, zorder=1)
    for j in range(ny + 1):
        ax.plot([x0, x0 + nx * h], [y0 + j * h] * 2, color=GRID, lw=0.45, zorder=1)


def shade(ax, x0, y0, h, cells):
    for i, j in cells:
        ax.add_patch(Rectangle((x0 + i * h, y0 + j * h), h, h, facecolor=FLIP,
                               edgecolor="none", zorder=2))


def boundary(ax, x0, y0, h, cells, lw=1.6):
    cells = set(cells)
    segs = {}
    for i, j in cells:
        for e in (((i, j), (i + 1, j)), ((i, j + 1), (i + 1, j + 1)),
                  ((i, j), (i, j + 1)), ((i + 1, j), (i + 1, j + 1))):
            segs[e] = segs.get(e, 0) + 1
    for (p, q), n in segs.items():
        if n % 2:
            ax.plot([x0 + p[0] * h, x0 + q[0] * h], [y0 + p[1] * h, y0 + q[1] * h],
                    color=RED, lw=lw, solid_capstyle="round", zorder=4)


def torus(ax, x0, y0, n, h):
    s = n * h
    ax.add_patch(Rectangle((x0, y0), s, s, facecolor="none", edgecolor=MUTED, lw=0.8,
                           ls=(0, (2.5, 1.5)), zorder=5))
    for (px, py, dx, dy) in ((x0, y0 + s / 2, 0, 1), (x0 + s, y0 + s / 2, 0, 1)):
        arrow(ax, (px, py - 0.05), (px, py + 0.05), color=MUTED, lw=0.7, ms=5)
    for (px, py) in ((x0 + s / 2, y0), (x0 + s / 2, y0 + s)):
        arrow(ax, (px - 0.07, py), (px + 0.01, py), color=MUTED, lw=0.7, ms=5)
        arrow(ax, (px - 0.01, py), (px + 0.07, py), color=MUTED, lw=0.7, ms=5)


def draw(output, preview=None):
    configure()
    W, H = 4.8, 3.30
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, W), ylim=(0, H), aspect="equal")
    ax.axis("off")

    # (a) local structure
    panel_label(ax, 0.04, 3.27, "(a)  qubits on faces")
    axes_glyph(ax, (0.13, 2.80))
    edge_star(ax, (0.42, 2.25))
    ax.text(0.72, 1.72, "$X$ check on an edge:", ha="center", fontsize=6.4)
    ax.text(0.72, 1.58, "its six faces", ha="center", fontsize=6.4)
    mid = cube(ax, (1.48, 2.06))
    ax.text(*mid, "$f$", ha="center", va="center", fontsize=7, zorder=6)
    ax.text(1.79, 1.72, "$Z$ check on a cube:", ha="center", fontsize=6.4)
    ax.text(1.79, 1.58, "its six faces", ha="center", fontsize=6.4)

    # (b) syndromes
    panel_label(ax, 2.50, 3.27, "(b)  syndromes are closed loops")
    h, x0, y0 = 0.20, 2.62, 2.18
    grid_cells(ax, x0, y0, 9, 4, h)
    flipped = [(1, 1), (2, 1), (2, 2), (6, 2)]
    shade(ax, x0, y0, h, flipped)
    boundary(ax, x0, y0, h, flipped)
    ax.text(x0 + 6.5 * h, y0 + 2.5 * h, "$f$", ha="center", va="center", fontsize=6.6, zorder=6)
    ax.text(3.52, 2.03, r"$Z_f$ on the shaded faces violates the $X$ checks", ha="center",
            fontsize=6.2)
    ax.text(3.52, 1.89, "on the red edges, the boundary of the flipped set", ha="center",
            fontsize=6.2)
    ax.text(3.52, 1.71, r"weight $e^{-w|s|}=(\tanh K)^{|s|}$:", ha="center", fontsize=6.4,
            color=BLUE)
    ax.text(3.52, 1.57, "Ising high-temperature expansion", ha="center", fontsize=6.4,
            color=BLUE)

    # (c) membrane
    panel_label(ax, 0.04, 1.36, "(c)  a logical membrane in one periodic coordinate plane")
    n, h = 6, 0.135
    xs, y0 = (0.30, 1.52, 2.74), 0.33
    torus(ax, xs[0], y0, n, h)
    disc = [(i, j) for i in (2, 3) for j in (2, 3)]
    grid_cells(ax, xs[0], y0, n, n, h)
    shade(ax, xs[0], y0, h, disc)
    boundary(ax, xs[0], y0, h, disc, lw=1.3)
    strip = [(i, j) for i in range(n) for j in (2, 3)]
    grid_cells(ax, xs[1], y0, n, n, h)
    shade(ax, xs[1], y0, h, strip)
    for j in (2, 4):
        ax.plot([xs[1], xs[1] + n * h], [y0 + j * h] * 2, color=RED, lw=1.3, zorder=4)
    torus(ax, xs[1], y0, n, h)
    grid_cells(ax, xs[2], y0, n, n, h)
    shade(ax, xs[2], y0, h, [(i, j) for i in range(n) for j in range(n)])
    torus(ax, xs[2], y0, n, h)
    for k in range(2):
        arrow(ax, (xs[k] + n * h + 0.07, y0 + n * h / 2), (xs[k + 1] - 0.07, y0 + n * h / 2),
              color=MUTED, lw=0.7, ms=6)
    s = n * h
    ax.text(xs[0] + s / 2, 0.20, r"disc: $|\partial|=4r$", ha="center", va="center",
            fontsize=6.4)
    ax.text(xs[1] + s / 2, 0.20, r"strip: $|\partial|=2L$", ha="center", va="center",
            fontsize=6.4)
    ax.text(xs[2] + s / 2, 0.20, r"plane: $|\partial|=0$", ha="center", va="center",
            fontsize=6.4)
    ax.text(xs[2] + s / 2, 0.07, r"logical $\bar Z$", ha="center", va="center",
            fontsize=6.4, color=BLUE)
    tx = 3.80
    for k, line in enumerate(("Energy $w\\,|\\partial|$.", "Built one face", "at a time, the",
                              "boundary reaches", "length of order $L$.")):
        ax.text(tx, 1.05 - 0.14 * k, line, ha="left", va="center", fontsize=6.4)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "model_geometry.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
