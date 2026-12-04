"""Render the hot-side slab, cell and seam geometry of Section 12 (schematic).

(a) Transverse plane of one tangent orientation: q_L = floor(L/k) disjoint
    k-vertex intervals in each transverse direction give q_L^2 slabs
    X_{j,B} = T_L^2 x P_{k-1}^2 (twelve directions j over both CSS sectors).
(b) Tangent torus of one slab: each tangent cycle is cut into m = floor(L/l)
    intervals, the first b_L of length l+1 and the rest of length l. Cell
    boundaries are seams; the closing bond is a seam, so no cell wraps.
(c) Two horizontally adjacent cells. Fine centres sit on a grid of spacing h
    inset by s; good sites carry marks, and C_W is the good component through
    the cell. On the shared seam the aligned rows are trimmed by P_0 at each end,
    rows with spacing at least 2R+2 are selected, and a coordinate-ordered
    connector of length at most 32(s+1) is opened in a fresh Bernoulli(zeta)
    field. Good/bad labels are drawn from a fixed pseudo-random seed.
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
import numpy as np
from matplotlib import pyplot as plt
from matplotlib.patches import Rectangle

from figure_style import INK, MUTED, BLUE, SEAM, configure, save_pdf

CELL = "#EAF4F1"
CELL_EDGE = "#86B8A9"
GOOD = "#116B68"
CONN = "#604790"
SLAB = "#9DB7CE"
TRIM = "#E6E2D8"


def panel_label(ax, x, y, text):
    ax.text(x, y, text, ha="left", va="top", fontsize=7.0, fontweight="bold", color=BLUE)


def periodic_square(ax, x0, y0, s):
    ax.add_patch(Rectangle((x0, y0), s, s, facecolor="none", edgecolor=MUTED, lw=0.8,
                           ls=(0, (2.5, 1.5)), zorder=5))


def panel_a(ax):
    x0, y0, s, q = 0.30, 1.98, 1.02, 5
    periodic_square(ax, x0, y0, s)
    c = s / q
    for i in range(q):
        for j in range(q):
            hl = (i, j) == (1, 2)
            ax.add_patch(Rectangle((x0 + i * c + 0.022, y0 + j * c + 0.022), c - 0.044,
                                   c - 0.044, facecolor=SLAB if hl else "#EAF2F8",
                                   edgecolor="#5E7FA3", lw=0.6 if hl else 0.4, zorder=2))
    hx, hy = x0 + 1.5 * c, y0 + 2.5 * c
    ax.text(hx, hy, "$B$", ha="center", va="center", fontsize=6.8, zorder=6)
    ax.text(x0 + s / 2, y0 - 0.09, "transverse plane (periodic)", ha="center", va="top",
            fontsize=6.0, color=MUTED)
    tx = 1.45
    for k, t in enumerate((r"$q_L=\lfloor L/k\rfloor$ disjoint", r"$k$-vertex intervals",
                           "per transverse axis:", r"$q_L^2$ squares $B$", "(free boundary)",
                           "", r"slab $X_{j,B}=\mathbb{T}_L^2\times P_{k-1}^2$",
                           r"12 directions $j$")):
        ax.text(tx, 2.93 - 0.125 * k, t, fontsize=6.2, va="center",
                color=BLUE if k >= 6 else INK)


def cuts(L, ell):
    m = L // ell
    b = L - m * ell
    sizes = [ell + 1] * b + [ell] * (m - b)
    return np.cumsum([0] + sizes)


def panel_b(ax):
    x0, y0, s = 2.62, 1.98, 1.02
    L, ell = 26, 4
    pos = cuts(L, ell) / L * s
    ax.add_patch(Rectangle((x0, y0), s, s, facecolor=CELL, edgecolor="none", zorder=1))
    for k, p in enumerate(pos):
        lw = 1.3 if 0 < k < len(pos) - 1 else 1.6
        ax.plot([x0 + p] * 2, [y0, y0 + s], color=SEAM, lw=lw, zorder=3)
        ax.plot([x0, x0 + s], [y0 + p] * 2, color=SEAM, lw=lw, zorder=3)
    ax.add_patch(Rectangle((x0 + pos[2], y0 + pos[3]), pos[4] - pos[2], pos[4] - pos[3],
                           facecolor="none", edgecolor=BLUE, lw=1.0, zorder=4))
    ax.text(x0 + pos[4] + 0.03, y0 + pos[4] + 0.02, "(c)", fontsize=6.2, color=BLUE,
            va="bottom")
    ax.text(x0 + s / 2, y0 - 0.09, r"tangent torus $\mathbb{T}_L^2$ of one slab", ha="center",
            va="top", fontsize=6.0, color=MUTED)
    tx = 3.77
    for k, (t, col) in enumerate(((r"cells $W=I_x\times I_y\times P_{k-1}^2$", INK),
                                  (r"sides of $\ell$ or $\ell+1$", INK),
                                  (r"vertices ($b_L<\ell$ long)", INK), ("", INK),
                                  ("seams (orange) are", SEAM), ("not resampled; the", SEAM),
                                  ("closing bond is a", SEAM), ("seam: no cell wraps", SEAM))):
        ax.text(tx, 2.93 - 0.125 * k, t, fontsize=6.2, va="center", color=col)


def panel_c(ax, rng):
    n, sp, inset = 7, 0.135, 0.10
    side = 2 * inset + (n - 1) * sp
    xL, xR, y0 = 0.26, 0.26 + side, 0.36
    for xc in (xL, xR):
        ax.add_patch(Rectangle((xc, y0), side, side, facecolor=CELL, edgecolor=CELL_EDGE,
                               lw=0.7, zorder=1))
    corr = 0.20
    ax.add_patch(Rectangle((xR - corr, y0), 2 * corr, side, facecolor="#F3E6D6",
                           edgecolor="none", zorder=1))
    for yy in (y0, y0 + side - inset * 0.9):
        ax.add_patch(Rectangle((xR - corr, yy), 2 * corr, inset * 0.9, facecolor=TRIM,
                               edgecolor="none", zorder=1))
    ax.plot([xR, xR], [y0, y0 + side], color=SEAM, lw=1.6, zorder=3)
    selected = (1, 3, 5)
    good = {}
    for c, xc in enumerate((xL, xR)):
        g = rng.random((n, n)) > 0.17
        for r in selected:
            g[n - 1 if c == 0 else 0, r] = True
        g[n - 1 if c == 0 else 0, 2] = c == 1
        good[c] = g
        # component reachable from the cell boundary
        comp, stack = set(), [(i, j) for i in range(n) for j in range(n)
                              if g[i, j] and (i in (0, n - 1) or j in (0, n - 1))]
        while stack:
            v = stack.pop()
            if v in comp:
                continue
            comp.add(v)
            i, j = v
            for u in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
                if 0 <= u[0] < n and 0 <= u[1] < n and g[u] and u not in comp:
                    stack.append(u)
        P = lambda i, j: (xc + inset + i * sp, y0 + inset + j * sp)
        for (i, j) in comp:
            for u in ((i + 1, j), (i, j + 1)):
                if u in comp:
                    ax.plot(*zip(P(i, j), P(*u)), color=GOOD, lw=1.4, zorder=3,
                            solid_capstyle="round")
        for i in range(n):
            for j in range(n):
                if g[i, j]:
                    ax.plot(*P(i, j), marker="o", ms=3.0, color=GOOD, zorder=4)
                else:
                    ax.plot(*P(i, j), marker="o", ms=3.0, mfc="white", mec="#8C99A8",
                            mew=0.7, zorder=4)
    for r in selected:
        a = (xL + inset + (n - 1) * sp, y0 + inset + r * sp)
        b = (xR + inset, y0 + inset + r * sp)
        jog = 0.022 if r != 3 else -0.022
        pts = [a, (a[0] + 0.05, a[1]), (a[0] + 0.05, a[1] + jog), (b[0] - 0.04, a[1] + jog),
               (b[0] - 0.04, b[1]), b]
        ax.plot(*zip(*pts), color=CONN, lw=1.5, zorder=5, solid_joinstyle="miter")
    ax.text(xL + side / 2, y0 + side + 0.06, "cell $W$", ha="center", va="bottom",
            fontsize=6.4)
    ax.text(xR + side / 2, y0 + side + 0.06, "cell $W'$", ha="center", va="bottom",
            fontsize=6.4)
    ax.text(xR, y0 - 0.06, "shared seam", ha="center", va="top", fontsize=6.2, color=SEAM)
    tx = 2.52
    items = [("o", GOOD, "good fine centre (spacing $h$, inset $s$)"),
             ("o_", "#8C99A8", "bad fine centre"),
             ("-", GOOD, r"$C_W$: good component through the cell"),
             ("-", CONN, r"connector, length $\leq 32(s+1)$,"),
             ("", CONN, r"opened in a fresh Bernoulli$(\zeta)$ field"),
             ("s", "#F3E6D6", r"corridor within $2(s+R+h+2)$ of the seam"),
             ("s", TRIM, r"first and last $P_0$ rows trimmed"),
             ("", INK, r"selected rows: spacing $\geq 2R+2$")]
    for k, (kind, col, text) in enumerate(items):
        y = y0 + side - 0.04 - 0.142 * k
        if kind == "o":
            ax.plot(tx, y, marker="o", ms=3.0, color=col)
        elif kind == "o_":
            ax.plot(tx, y, marker="o", ms=3.0, mfc="white", mec=col, mew=0.7)
        elif kind == "-":
            ax.plot([tx - 0.06, tx + 0.06], [y, y], color=col, lw=1.5)
        elif kind == "s":
            ax.add_patch(Rectangle((tx - 0.06, y - 0.04), 0.12, 0.08, facecolor=col,
                                   edgecolor="none"))
        ax.text(tx + 0.12, y, text, fontsize=6.2, va="center", color=INK)
    ax.text(0.10, 0.07, r"$\mathbf{P}(W\ \mathrm{good})\geq1-\delta_{\rm cell}$;"
            r"  a seam between good cells fails with probability"
            r" $\leq\exp\{-M_*\zeta^{D_{\rm path}}\}$.", fontsize=6.3, va="center")


def draw(output, preview=None):
    configure()
    W, H = 4.8, 3.40
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, W), ylim=(0, H), aspect="equal")
    ax.axis("off")
    rng = np.random.default_rng(4120)
    panel_label(ax, 0.04, 3.37, "(a)  slabs")
    panel_label(ax, 2.45, 3.37, "(b)  cells and seams")
    panel_label(ax, 0.04, 1.68, "(c)  connectors across one seam")
    panel_a(ax)
    panel_b(ax)
    panel_c(ax, rng)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "slab_cells.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
