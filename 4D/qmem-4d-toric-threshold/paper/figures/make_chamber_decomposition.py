"""Render the chamber decomposition of Section 21 (schematic).

(a) On a coordinate sheet (i, j) where the logical character is negative,
    M = floor(L/(4R+1)) winding tubes run along e_i at evenly spaced stations of
    the j-circle; each carries a closed walk Gamma_m of axial winding one.
    Adjacent tubes are compared through E = Gamma_m + Gamma_{m+1}, an even set of
    zero axial class that native words fill inside their common cylinder.
(b) One tube, drawn with a single transverse coordinate. The axial circle is cut
    into n = floor(L/(2R+1)) chambers of 2R+1 sites; the last one has rho extra
    sites. Only one axial edge joins successive chambers, at the common
    transverse offset v_perp (the cut edge); every other edge between chambers
    belongs to the conditioned exterior b. Open FK paths join each centre a_j
    to its ports a_j +- R e_i + v_perp. With the cut edges they form Gamma.
    The lattice paths are drawn from a fixed pseudo-random seed.
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
import numpy as np
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

from figure_style import INK, MUTED, BLUE, configure, save_pdf

WALK = "#116B68"
CUT = "#B03A2E"
TUBE = "#EAF2F8"
TUBE_EDGE = "#8FAFCB"
PAIR = "#F0EDF7"
PORT = "#604790"


def arrow(ax, p, q, color=INK, lw=0.7, ms=6, style="-|>"):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=ms, color=color,
                                 lw=lw, shrinkA=0, shrinkB=0, zorder=7))


def bracket(ax, p, q, text, side=1, off=0.06, fs=6.2, color=MUTED):
    p, q = np.asarray(p, float), np.asarray(q, float)
    d = q - p
    nrm = np.array([-d[1], d[0]]) / np.hypot(*d) * side
    a, b = p + nrm * off, q + nrm * off
    ax.plot([p[0] + nrm[0] * off * 0.4, a[0], b[0], q[0] + nrm[0] * off * 0.4],
            [p[1] + nrm[1] * off * 0.4, a[1], b[1], q[1] + nrm[1] * off * 0.4],
            color=color, lw=0.6, zorder=6)
    m = (a + b) / 2 + nrm * 0.075
    ax.text(*m, text, ha="center", va="center", fontsize=fs, color=color, zorder=7)


def lattice_path(rng, start, end, box, wander=0.45):
    """Self-avoiding lattice path from start to end inside box (inclusive)."""
    (x0, x1), (y0, y1) = box
    path, seen = [tuple(start)], {tuple(start)}
    cur = tuple(start)
    for _ in range(400):
        if cur == tuple(end):
            break
        dx, dy = np.sign(end[0] - cur[0]), np.sign(end[1] - cur[1])
        moves = []
        if dx:
            moves.append((dx, 0))
        if dy:
            moves.append((0, dy))
        if rng.random() < wander:
            moves = [(0, 1), (0, -1), (1, 0), (-1, 0)]
            rng.shuffle(moves)
        else:
            rng.shuffle(moves)
        for mx, my in moves:
            nxt = (cur[0] + mx, cur[1] + my)
            if x0 <= nxt[0] <= x1 and y0 <= nxt[1] <= y1 and nxt not in seen:
                cur = nxt
                break
        else:
            break
        path.append(cur)
        seen.add(cur)
    while cur != tuple(end):  # finish monotonically
        if cur[0] != end[0]:
            cur = (cur[0] + int(np.sign(end[0] - cur[0])), cur[1])
        else:
            cur = (cur[0], cur[1] + int(np.sign(end[1] - cur[1])))
        path.append(cur)
    return path


def panel_a(ax, rng):
    x0, y0, s = 0.30, 0.50, 1.34
    ax.add_patch(Rectangle((x0, y0), s, s, facecolor="white", edgecolor=MUTED, lw=0.8,
                           ls=(0, (2.5, 1.5)), zorder=1))
    M, band = 4, 0.16
    ys = [y0 + s * (k + 0.5) / M for k in range(M)]
    ax.add_patch(Rectangle((x0, ys[1]), s, ys[2] - ys[1], facecolor=PAIR, edgecolor="none",
                           zorder=1))
    xs = np.linspace(0, 1, 200)
    for k, yc in enumerate(ys):
        ax.add_patch(Rectangle((x0, yc - band / 2), s, band, facecolor=TUBE,
                               edgecolor=TUBE_EDGE, lw=0.7, zorder=2))
        ph = rng.uniform(0, 2 * np.pi, 3)
        wob = (0.030 * np.sin(2 * np.pi * 3 * xs + ph[0]) + 0.018 * np.sin(2 * np.pi * 7 * xs
               + ph[1]) + 0.010 * np.sin(2 * np.pi * 11 * xs + ph[2]))
        ax.plot(x0 + s * xs, yc + wob, color=WALK, lw=1.0, zorder=3)
    ax.text(x0 + s + 0.05, ys[1], r"$\Gamma_m$", fontsize=6.6, color=WALK, va="center")
    ax.text(x0 + s + 0.05, ys[2], r"$\Gamma_{m+1}$", fontsize=6.6, color=WALK, va="center")
    arrow(ax, (x0, y0 - 0.10), (x0 + 0.32, y0 - 0.10), color=MUTED, lw=0.6, ms=5)
    ax.text(x0 + 0.37, y0 - 0.10, "$e_i$ (axial)", fontsize=6.2, color=MUTED, va="center")
    arrow(ax, (x0 - 0.10, y0), (x0 - 0.10, y0 + 0.32), color=MUTED, lw=0.6, ms=5)
    ax.text(x0 - 0.10, y0 + 0.40, "$e_j$", fontsize=6.2, color=MUTED, ha="center")
    tx = 2.12
    lines = [(r"sheet $(i,j)$ on which $\chi$ is negative", INK),
             (r"$M=\lfloor L/(4R+1)\rfloor$ tubes along $e_i$, evenly spaced", INK),
             (r"on the $j$-circle; transverse boxes of radius $R$", INK),
             ("", INK),
             (r"adjacent pair (shaded): $E=\Gamma_m+\Gamma_{m+1}$ is even", WALK),
             ("with zero axial class; native words fill it", WALK),
             ("inside the cylinder spanned by the two tubes", WALK)]
    for k, (t, c) in enumerate(lines):
        ax.text(tx, y0 + s - 0.12 - 0.155 * k, t, fontsize=6.4, color=c, va="center")


def panel_b(ax, rng):
    h = 0.084
    X0, Y0 = 0.40, 0.30
    R, rho, n = 3, 2, 5
    w = 2 * R + 1
    vperp = -2
    py = R + vperp
    starts = [k * w for k in range(n)]
    widths = [w] * (n - 1) + [w + rho]
    L = sum(widths)

    def P(x, y):
        return X0 + x * h, Y0 + y * h

    ax.add_patch(Rectangle((X0 - 0.5 * h, Y0 - 0.5 * h), L * h, w * h, facecolor="none",
                           edgecolor=MUTED, lw=0.7, ls=(0, (2.5, 1.5)), zorder=1))
    for xe in (X0 - 0.5 * h, X0 + (L - 0.5) * h):
        arrow(ax, (xe, Y0 + 3.6 * h), (xe, Y0 + 5.2 * h), color=MUTED, lw=0.6, ms=4.5)
    for x, wd in zip(starts, widths):
        ax.add_patch(Rectangle(P(x - 0.32, -0.32), (wd - 1 + 0.64) * h, (w - 1 + 0.64) * h,
                               facecolor=TUBE, edgecolor=TUBE_EDGE, lw=0.7, zorder=2))
        for xx in range(x, x + wd):
            for yy in range(w):
                ax.plot(*P(xx, yy), marker="o", ms=0.9, color="#9AAABB", zorder=2)
    for k in range(n - 1):
        xb = starts[k] + widths[k] - 1
        for yy in range(w):
            if yy != py:
                ax.plot(*zip(P(xb, yy), P(xb + 1, yy)), color="#7D8DA0", lw=0.7,
                        ls=(0, (1, 1)), zorder=2)
        ax.plot(*zip(P(xb, py), P(xb + 1, py)), color=CUT, lw=2.2, zorder=5,
                solid_capstyle="butt")
    ax.plot(*zip(P(L - 1, py), P(L - 0.5, py)), color=CUT, lw=2.2, zorder=5,
            solid_capstyle="butt")
    ax.plot(*zip(P(-0.5, py), P(0, py)), color=CUT, lw=2.2, zorder=5, solid_capstyle="butt")
    for k, (x, wd) in enumerate(zip(starts, widths)):
        a = (x + R, R)
        box = ((x, x + wd - 1), (0, w - 1))
        left = (x, py)
        if k < n - 1:
            right = (x + 2 * R, py)
            segs = [lattice_path(rng, a, left, box, 0.3),
                    lattice_path(rng, a, right, box, 0.3)]
        else:
            shifted = (x + R + rho, R)
            right = (x + wd - 1, py)
            segs = [lattice_path(rng, a, left, box, 0.3), [a, shifted],
                    lattice_path(rng, shifted, right, ((x + rho, x + wd - 1), (0, w - 1)), 0.3)]
            ax.plot(*P(*shifted), marker="o", ms=3.0, color=WALK, mfc="white", zorder=6)
        for sg in segs:
            pts = np.array([P(*q) for q in sg])
            ax.plot(pts[:, 0], pts[:, 1], color=WALK, lw=1.15, zorder=4,
                    solid_joinstyle="round")
        ax.plot(*P(*a), marker="o", ms=3.2, color=WALK, zorder=6)
        for pt in (left, right):
            ax.plot(*P(*pt), marker="s", ms=2.4, color=PORT, zorder=6)
    ax.text(*P(starts[1] + R, R + 0.9), "$a_j$", ha="center", va="bottom", fontsize=6.6,
            color=WALK, zorder=8, bbox=dict(boxstyle="square,pad=0.05", fc=TUBE, ec="none"))
    top = w - 0.4
    bracket(ax, P(starts[1] - 0.3, top), P(starts[1] + w - 0.7, top),
            r"chamber: $2R+1$ sites", side=1, off=0.05)
    bracket(ax, P(starts[4] - 0.3, top), P(starts[4] + w + rho - 0.7, top),
            r"last chamber: $2R+1+\rho$", side=1, off=0.05)
    bracket(ax, P(-0.7, -0.3), P(-0.7, w - 0.7), r"$2R+1$", side=1, off=0.05)
    lab = [(r"cut edge: $s_e=r_e+\tau$", CUT, (0.20, 0.10), P(starts[0] + 2 * R + 0.5, py)),
           (r"port $a_j+Re_i+v_\perp$", PORT, (1.62, 0.10), P(starts[2] + 2 * R, py)),
           ("dotted: exterior $b$", MUTED, (0.86, -0.07), P(starts[1] + w - 0.5, 4)),
           (r"$\rho$ axial edges to the shifted centre", WALK, (2.12, -0.07),
            P(starts[4] + R + rho, R))]
    for text, col, xy_t, xy in lab:
        ax.annotate(text, xy=xy, xytext=xy_t, fontsize=6.2, color=col, ha="left",
                    va="center", zorder=8,
                    arrowprops=dict(arrowstyle="-", color=col, lw=0.6, shrinkA=1, shrinkB=1.5,
                                    relpos=(0.15, 0.5)))
    tx = P(L, 0)[0] + 0.10
    for k, (t, c) in enumerate(((r"$\Gamma$: closed walk,", WALK), ("axial winding one", WALK),
                                ("", WALK), (r"tag $\tau$: one axial", CUT),
                                ("homology bit", CUT), ("per tube", CUT))):
        ax.text(tx, Y0 + 0.56 - 0.12 * k, t, fontsize=6.2, color=c, va="center")
    ax.text(0.10, -0.30, r"Each port is reached with probability "
            r"$\geq c(R+1)^{-(d-1)}e^{-m(K)(R+1)}$; with the cut edges open,",
            fontsize=6.3, ha="left", va="center")
    ax.text(0.10, -0.45, r"the witness costs $\log B\leq C\,[R+(L/R)\log(R+1)+m(K)L]$.",
            fontsize=6.3, ha="left", va="center")


def draw(output, preview=None):
    configure()
    W, Ha, Hb = 4.8, 1.68, 1.80
    fig = plt.figure(figsize=(W, Ha + Hb), facecolor="white")
    rng = np.random.default_rng(20261204)
    axa = fig.add_axes((0, Hb / (Ha + Hb), 1, Ha / (Ha + Hb)))
    axa.set(xlim=(0, W), ylim=(0.29, 0.29 + Ha), aspect="equal")
    axa.axis("off")
    axa.text(0.04, Ha + 0.26, "(a)  winding tubes on a coordinate sheet", ha="left",
             va="top", fontsize=7.0, fontweight="bold", color=BLUE)
    panel_a(axa, rng)
    axb = fig.add_axes((0, 0, 1, Hb / (Ha + Hb)))
    axb.set(xlim=(0, W), ylim=(-0.58, Hb - 0.58), aspect="equal")
    axb.axis("off")
    axb.text(0.04, Hb - 0.61, "(b)  one tube: chambers, ports and cut edges", ha="left",
             va="top", fontsize=7.0, fontweight="bold", color=BLUE)
    panel_b(axb, rng)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path,
                        default=here / "chamber_decomposition.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
