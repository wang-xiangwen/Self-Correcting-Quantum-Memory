"""Render the relay exchange of Section 17 (schematic; replaces the picture-mode Fig. 4).

(a) Transverse section of the i-directed tubes. One winding component is
    parked on axis a, offset from b_0 in direction k by 2 rho + 3b + 1. Its
    partner moves through M = ceil(sqrt L) stations b_0, ..., b_M = b_0 once
    around the j period. Spectator axes form a full j-orbit at transverse
    l-distance floor(L/2).
(b) One relay step. The physical copy X carries marked winding components at
    a and b_{m-1}; partner m carries components at b_m and a spectator a'.
    E is the union of the parts at the two exchange tubes, each of class e_i,
    and (X, Y) -> (X + E, Y + E) is a weight-preserving involution that moves
    the marked component of X from b_{m-1} to b_m.
(c) The native scan of that step, in a longitudinal (i, j) section of the scan
    cylinder. Prisms are flipped layer by layer along i; at layer c the applied
    boundary is E_{<c} + sigma_0 + sigma_c, where sigma_0 and sigma_c are the
    cross-tube matching paths, so the extra boundary is O(sqrt L).
Component shapes are drawn from a fixed pseudo-random seed.
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
import numpy as np
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

from figure_style import INK, MUTED, BLUE, TEAL, PURPLE, SEAM, configure, save_pdf

RED = "#B03A2E"
FILL = "#C9D9EA"
EXCH = "#F3E6D6"
GRAYF = "#8C99A8"


def arrow(ax, p, q, color=INK, lw=0.7, ms=6, ls="-", z=6):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=ms, color=color,
                                 lw=lw, ls=ls, shrinkA=0, shrinkB=0, zorder=z))


def panel_label(ax, x, y, text):
    ax.text(x, y, text, ha="left", va="top", fontsize=7.0, fontweight="bold", color=BLUE)


def tube(ax, c, side, face, edge, lw=0.7, z=4):
    ax.add_patch(Rectangle((c[0] - side / 2, c[1] - side / 2), side, side, facecolor=face,
                           edgecolor=edge, lw=lw, zorder=z))


def text_block(ax, x, y, lines, dy=0.112, size=6.0):
    for k, line in enumerate(lines):
        col = INK
        if isinstance(line, tuple):
            line, col = line
        ax.text(x, y - dy * k, line, ha="left", va="center", fontsize=size, color=col)


def panel_a(ax, top):
    S, x0 = 1.00, 0.24
    y0 = top - 0.24 - S
    ax.add_patch(Rectangle((x0, y0), S, S, facecolor="#F7F9FB", edgecolor=MUTED, lw=0.8,
                           ls=(0, (2.5, 1.5)), zorder=1))
    M, side = 5, 0.075
    ys, yp = y0 + 0.32 * S, y0 + 0.82 * S
    xs = [x0 + (0.10 + m / M) * S for m in range(M)]
    for m, x in enumerate(xs):
        tube(ax, (x, yp), side, "#D5DCE4" if m == 2 else "white", GRAYF, lw=0.6)
        tube(ax, (x, ys), side, "#F6DCD8", RED)
    ax.text(xs[2], yp + 0.075, "$a'$", ha="center", va="bottom", fontsize=6.4, color=MUTED)
    ax.text(x0 + S / 2, yp - 0.085, r"spectator orbit", ha="center", va="top", fontsize=5.6,
            color=MUTED)
    for m in range(M - 1):
        arrow(ax, (xs[m] + 0.055, ys), (xs[m + 1] - 0.055, ys), color=RED, lw=0.9, ms=5.5)
    arrow(ax, (xs[-1] + 0.055, ys), (x0 + S + 0.01, ys), color=RED, lw=0.9, ms=5.5)
    arrow(ax, (x0 - 0.01, ys), (xs[0] - 0.055, ys), color=RED, lw=0.9, ms=5.5)
    for m, lab in ((0, "$b_0$"), (1, "$b_1$"), (M - 1, "$b_{M-1}$")):
        ax.text(xs[m], ys + 0.07, lab, ha="center", va="bottom", fontsize=6.2, color=RED)
    pa = (xs[0] - 0.02, ys - 0.20)
    ax.plot([xs[0], pa[0]], [ys - 0.04, pa[1] + 0.04], color=TEAL, lw=0.6, ls=(0, (1.5, 1.2)),
            zorder=3)
    tube(ax, pa, side, "#D3EBE6", TEAL)
    ax.text(pa[0] + 0.07, pa[1], "$a$", ha="left", va="center", fontsize=6.6, color=TEAL)
    # axes glyph
    o = np.array([x0 + 0.10, y0 - 0.21])
    for v, lab in (((0.13, 0.0), "$j$"), ((0.0, 0.10), r"$\ell$"), ((-0.06, -0.06), "$k$")):
        q = o + np.array(v)
        arrow(ax, o, q, color=MUTED, lw=0.6, ms=4.5)
        d = np.array(v) / np.hypot(*v) * 0.05
        ax.text(*(q + d), lab, ha="center", va="center", fontsize=5.8, color=MUTED)
    text_block(ax, x0 + S + 0.09, top - 0.30, [
        ("parked: axis $a$", TEAL),
        (r"moving: $b_0\to\cdots\to b_M=b_0$,", RED),
        ("once around the $j$ period", RED),
        r"$M=\lceil\sqrt{L}\,\rceil$ steps, each of",
        r"length $\lfloor L/M\rfloor$ or $\lceil L/M\rceil$",
        r"$a$ sits $2\rho+3b+1$ from $b_0$",
        r"in direction $k$",
        r"spectators $a'$: a $j$-orbit at",
        r"$\ell$-distance $\lfloor L/2\rfloor$ from $a$"], dy=0.108)


def grid_state(ax, x0, ytop, state, title, rowlab=True):
    cw, ch = 0.20, 0.17
    cols = ("$a$", "$b_{m-1}$", "$b_m$", "$a'$")
    ax.text(x0 + 2 * cw, ytop, title, ha="center", va="bottom", fontsize=6.4, color=BLUE)
    for c, lab in enumerate(cols):
        ax.text(x0 + (c + 0.5) * cw, ytop - 0.04, lab, ha="center", va="top", fontsize=6.0)
    gy = ytop - 0.18 - 2 * ch
    ax.add_patch(Rectangle((x0 + cw, gy), 2 * cw, 2 * ch, facecolor=EXCH, edgecolor="none",
                           zorder=1))
    for r in range(3):
        ax.plot([x0, x0 + 4 * cw], [gy + r * ch] * 2, color=GRAYF, lw=0.5, zorder=2)
    for c in range(5):
        ax.plot([x0 + c * cw] * 2, [gy, gy + 2 * ch], color=GRAYF, lw=0.5, zorder=2)
    for r, name in enumerate(("$X$", "$Y$")):
        yy = gy + (1.5 - r) * ch
        if rowlab:
            ax.text(x0 - 0.04, yy, name, ha="right", va="center", fontsize=6.4)
        for c, col in state[r]:
            ax.plot(x0 + (c + 0.5) * cw, yy, marker="o", ms=4.6, color=col, zorder=4)
    return gy


def panel_b(ax, top, xl):
    before = [((0, TEAL), (1, RED)), ((2, PURPLE), (3, GRAYF))]
    after = [((0, TEAL), (2, PURPLE)), ((1, RED), (3, GRAYF))]
    yt = top - 0.30
    gy = grid_state(ax, xl + 0.30, yt, before, "before")
    grid_state(ax, xl + 1.48, yt, after, "after")
    ymid = gy + 0.17
    arrow(ax, (xl + 1.12, ymid), (xl + 1.30, ymid), color=MUTED, lw=0.8)
    ax.text(xl + 1.21, ymid + 0.05, r"$\triangle E$", ha="center", va="bottom", fontsize=6.0,
            color=MUTED)
    text_block(ax, xl + 0.06, gy - 0.12, [
        r"$X$: physical copy; $Y$: partner from $\mathcal{P}(b_m,a')$.",
        r"$E$: the parts at the two exchange tubes (shaded),",
        r"each of class $e_i$. $(X,Y)\mapsto(X\triangle E,\,Y\triangle E)$",
        "is a weight-preserving involution.",
        (r"Nucleation and closure exchange at $(a,b_0)$.", MUTED)], dy=0.112)


def staircase(rng, n, base, amp):
    v, out = 0, []
    for _ in range(n):
        v = int(np.clip(v + rng.integers(-1, 2), -2, 2))
        out.append(base + amp * v)
    return np.array(out)


def step_line(ax, xs, ys, i0, i1, **kw):
    """Draw a lattice staircase over layers i0..i1-1 (layer k spans xs[k]..xs[k+1])."""
    px, py = [], []
    for k in range(i0, i1):
        if px and py[-1] != ys[k]:
            px.append(xs[k])
            py.append(ys[k])
        px += [xs[k], xs[k + 1]]
        py += [ys[k], ys[k]]
    ax.plot(px, py, **kw)


def panel_c(ax, top):
    rng = np.random.default_rng(20261204)
    n, lw_layer = 24, 0.10
    x0 = 0.32
    xs = x0 + lw_layer * np.arange(n + 1)
    yb, yt, r = top - 1.25, top - 0.52, 0.095
    xe = xs[-1]
    for yc, lab, col in ((yb, r"tube $b_{m-1}$", RED), (yt, r"tube $b_m$", PURPLE)):
        ax.add_patch(Rectangle((x0, yc - r), xe - x0, 2 * r, facecolor="#F4F6F8",
                               edgecolor="none", zorder=1))
        ax.text(xe + 0.05, yc, lab, ha="left", va="center", fontsize=6.0, color=col)
    ax.add_patch(Rectangle((x0, yb - r - 0.07), xe - x0, yt - yb + 2 * r + 0.14,
                           facecolor="none", edgecolor=MUTED, lw=0.8, ls=(0, (2.5, 1.5)),
                           zorder=5))
    gam = staircase(rng, n, yb, 0.028)
    lam = staircase(rng, n, yt, 0.028)
    c = 15
    for k in range(c):
        ax.add_patch(Rectangle((xs[k], gam[k]), lw_layer, lam[k] - gam[k], facecolor=FILL,
                               edgecolor="none", zorder=2))
    step_line(ax, xs, gam, 0, c, color=RED, lw=1.0, ls=(0, (1.2, 1.3)), zorder=3)
    step_line(ax, xs, lam, c, n, color=PURPLE, lw=1.0, ls=(0, (1.2, 1.3)), zorder=3)
    step_line(ax, xs, gam, c, n, color=RED, lw=1.6, zorder=4, solid_capstyle="round")
    step_line(ax, xs, lam, 0, c, color=RED, lw=1.6, zorder=4, solid_capstyle="round")
    ax.plot([xs[c]] * 2, [gam[c], lam[c - 1]], color=SEAM, lw=1.8, zorder=4)
    ax.plot([xs[0]] * 2, [gam[n - 1], lam[0]], color=SEAM, lw=1.8, zorder=4)
    ax.text(xs[c] + 0.04, (yb + yt) / 2, r"$\sigma_c$", ha="left", va="center", fontsize=6.6,
            color=SEAM)
    ax.text(xs[0] + 0.04, (yb + yt) / 2, r"$\sigma_0$", ha="left", va="center", fontsize=6.6,
            color=SEAM)
    ax.text(xs[c], yt + r + 0.135, "layer $c$", ha="center", va="bottom", fontsize=6.0)
    arrow(ax, (xs[c] - 0.18, yt + r + 0.105), (xs[c] + 0.18, yt + r + 0.105), color=MUTED,
          lw=0.7, ms=5)
    ax.text(xs[4], yb - 0.035, r"$\Gamma$", ha="center", va="top", fontsize=6.4, color=RED)
    ax.text(xs[20], yt - r + 0.005, r"$\Lambda$", ha="center", va="bottom", fontsize=6.4,
            color=PURPLE)
    arrow(ax, (x0, yb - r - 0.17), (x0 + 0.30, yb - r - 0.17), color=MUTED, lw=0.6, ms=4.5)
    ax.text(x0 + 0.34, yb - r - 0.17, r"$i$ (period $L$; the two ends are identified)",
            ha="left", va="center", fontsize=5.8, color=MUTED)
    tx = 3.42
    items = [("-", RED, 1.6, "current syndrome of $X$"),
             ("-", SEAM, 1.8, r"matching paths $\sigma_0,\sigma_c$"),
             ("s", FILL, 0, "faces applied so far"),
             (":", RED, 1.0, r"$\Gamma$ (from $X$), erased"),
             (":", PURPLE, 1.0, r"$\Lambda$ (from $Y$), still to add"),
             ("d", MUTED, 0.8, "scan cylinder")]
    for k, (kind, col, lw, text) in enumerate(items):
        y = top - 0.30 - 0.115 * k
        if kind == "s":
            ax.add_patch(Rectangle((tx - 0.07, y - 0.04), 0.14, 0.08, facecolor=col,
                                   edgecolor="none"))
        else:
            ls = {"-": "-", ":": (0, (1.2, 1.3)), "d": (0, (2.5, 1.5))}[kind]
            ax.plot([tx - 0.07, tx + 0.07], [y, y], color=col, lw=lw, ls=ls)
        ax.text(tx + 0.12, y, text, ha="left", va="center", fontsize=6.0)
    text_block(ax, tx - 0.07, top - 0.30 - 0.115 * 6 - 0.05, [
        r"applied boundary: $E_{<c}+\sigma_0+\sigma_c$",
        r"extra length $O(\sqrt{L})$ at every slot",
        r"$(M+2)L^2$ slots with idle padding",
        (r"whole schedule: sign product $-1$", BLUE)], dy=0.112)


def draw(output, preview=None):
    configure()
    W, H = 4.8, 3.37
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, W), ylim=(0, H), aspect="equal")
    ax.axis("off")
    top1, top2, xm = H - 0.03, H - 1.70, 2.42
    panel_label(ax, 0.04, top1, "(a)  exchange schedule")
    panel_label(ax, xm, top1, "(b)  one relay step")
    panel_label(ax, 0.04, top2, "(c)  native scan of that step (longitudinal section)")
    panel_a(ax, top1)
    panel_b(ax, top1, xm)
    panel_c(ax, top2)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "relay_exchange.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
