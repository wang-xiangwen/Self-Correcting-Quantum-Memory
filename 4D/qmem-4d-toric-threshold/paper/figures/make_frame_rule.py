"""Render the prescribed correction D_s of Sec. 2 and Section 7 (schematic).

All panels show one periodic coordinate plane of a single CSS sector; syndromes
are closed edge chains (red), fillings are face chains (shaded).
(a) A zero-winding component whose coordinate projections lie in arcs shorter
    than L/2 has a unique intrinsic cyclic box (dashed; it may cross the seam).
    The decoder fills it with a minimum face chain inside that box.
(b) Winding components are grouped: the least-cardinality zero-sum
    subcollection (here two loops of class e_1) is filled by the whole-torus
    minimum. Zero-winding components stay singletons.
(c) Inside G_tau (all projection arcs at most tau) a single-face update f keeps
    every affected component in the box B_f with sides 2 tau + 1 < L/2, so the
    residue F(s) + f + F(s + d f) is a closed surface in B_f and hence a
    stabilizer (Lemma projection-safety).
(d) Outside G_tau the residue need not be a stabilizer: when the two strips
    between two winding loops have nearly equal area, one update switches the
    whole-torus minimum to the other strip and the residue is a full plane.
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

from figure_style import INK, MUTED, BLUE, GRID, configure, save_pdf

RED = "#B03A2E"
FILL = "#9DB7CE"
BOX = "#116B68"
FACE = "#604790"
PLANE = "#DDD6EC"


def arrow(ax, p, q, color=INK, lw=0.7, ms=6):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=ms, color=color,
                                 lw=lw, shrinkA=0, shrinkB=0, zorder=6))


def panel_label(ax, x, y, text):
    ax.text(x, y, text, ha="left", va="top", fontsize=7.0, fontweight="bold", color=BLUE)


def grid(ax, x0, y0, nx, ny, h):
    for i in range(nx + 1):
        ax.plot([x0 + i * h] * 2, [y0, y0 + ny * h], color=GRID, lw=0.4, zorder=1)
    for j in range(ny + 1):
        ax.plot([x0, x0 + nx * h], [y0 + j * h] * 2, color=GRID, lw=0.4, zorder=1)


def torus_frame(ax, x0, y0, n, h):
    s = n * h
    ax.add_patch(Rectangle((x0, y0), s, s, facecolor="none", edgecolor=MUTED, lw=0.8,
                           ls=(0, (2.5, 1.5)), zorder=5))


def shade(ax, x0, y0, h, cells, color=FILL):
    for i, j in cells:
        ax.add_patch(Rectangle((x0 + i * h, y0 + j * h), h, h, facecolor=color,
                               edgecolor="none", zorder=2))


def boundary(ax, x0, y0, h, cells, L=None, lw=1.5):
    """Draw the F2 boundary of a face set; with L given, coordinates are periodic."""
    segs = {}
    for i, j in cells:
        for p, q in (((i, j), (i + 1, j)), ((i, j + 1), (i + 1, j + 1)),
                     ((i, j), (i, j + 1)), ((i + 1, j), (i + 1, j + 1))):
            if L is not None:
                p, q = (p[0] % L, p[1] % L), (q[0] % L, q[1] % L)
                if p[0] == q[0] and q[1] == 0:
                    q = (q[0], L)
                if p[1] == q[1] and q[0] == 0:
                    q = (L, q[1])
            key = (p, q)
            segs[key] = segs.get(key, 0) + 1
    for (p, q), n in segs.items():
        if n % 2 == 0:
            continue
        copies = [(p, q)]
        if L is not None and p[0] == q[0] == 0:
            copies.append(((L, p[1]), (L, q[1])))
        if L is not None and p[1] == q[1] == 0:
            copies.append(((p[0], L), (q[0], L)))
        for a, b in copies:
            ax.plot([x0 + a[0] * h, x0 + b[0] * h], [y0 + a[1] * h, y0 + b[1] * h],
                    color=RED, lw=lw, solid_capstyle="round", zorder=4)


def box_piece(ax, x0, y0, h, i0, i1, j0, j1, open_left=False, open_right=False, d=0.28):
    """Dashed box around cells i0..i1-1, j0..j1-1, optionally open at the seam."""
    xa = x0 + (i0 - (0 if open_left else d)) * h
    xb = x0 + (i1 + (0 if open_right else d)) * h
    ya, yb = y0 + (j0 - d) * h, y0 + (j1 + d) * h
    style = dict(color=BOX, lw=0.9, ls=(0, (2.2, 1.4)), zorder=5)
    ax.plot([xa, xb], [ya, ya], **style)
    ax.plot([xa, xb], [yb, yb], **style)
    if not open_left:
        ax.plot([xa, xa], [ya, yb], **style)
    if not open_right:
        ax.plot([xb, xb], [ya, yb], **style)


def face_mark(ax, x0, y0, h, cell, label=True):
    i, j = cell
    ax.add_patch(Rectangle((x0 + i * h, y0 + j * h), h, h, facecolor="none", edgecolor=FACE,
                           lw=1.1, zorder=6))
    if label:
        ax.text(x0 + (i + 0.5) * h, y0 + (j + 0.5) * h, "$f$", ha="center", va="center",
                fontsize=6.0, color=FACE, zorder=7)


def text_block(ax, x, y, lines, dy=0.128, size=6.2):
    for k, line in enumerate(lines):
        col = INK
        if isinstance(line, tuple):
            line, col = line
        ax.text(x, y - dy * k, line, ha="left", va="center", fontsize=size, color=col)


def strip(h_low, h_high):
    return [(x, y) for x in range(len(h_low)) for y in range(h_low[x], h_high[x])]


def panel_a(ax, top):
    L, h = 12, 0.085
    x0, y0 = 0.16, top - 0.20 - L * h
    grid(ax, x0, y0, L, L, h)
    c1 = [(2, 6), (3, 6), (3, 7), (4, 7), (3, 8)]
    c2 = [(10, 2), (11, 2), (0, 2), (1, 2), (11, 3), (0, 3), (0, 4)]
    for c in (c1, c2):
        shade(ax, x0, y0, h, c)
        boundary(ax, x0, y0, h, c, L=L)
    box_piece(ax, x0, y0, h, 2, 5, 6, 9)
    box_piece(ax, x0, y0, h, 10, 12, 2, 5, open_right=True)
    box_piece(ax, x0, y0, h, 0, 2, 2, 5, open_left=True)
    torus_frame(ax, x0, y0, L, h)
    ax.text(x0 + 5.35 * h, y0 + 8.5 * h, "$C$", ha="left", va="center", fontsize=6.6,
            color=RED, zorder=7)
    ax.text(x0 + 2.35 * h, y0 + 4.5 * h, "$C'$", ha="left", va="center", fontsize=6.6,
            color=RED, zorder=7)
    text_block(ax, x0 + L * h + 0.12, top - 0.27, [
        "Zero winding; projection",
        r"arcs shorter than $L/2$.",
        "Unique intrinsic cyclic",
        ("box (dashed), which may", BOX),
        ("cross the seam ($C'$).", BOX),
        "",
        "Correction: a minimum",
        ("filling inside the box;", BLUE),
        "ties by sorted face list."], dy=0.118, size=6.0)


def panel_b(ax, top, xl):
    L, h = 12, 0.085
    x0, y0 = xl + 0.12, top - 0.20 - L * h
    grid(ax, x0, y0, L, L, h)
    lo = [2, 2, 2, 3, 3, 2, 2, 2, 1, 1, 2, 2]
    hi = [6, 6, 7, 7, 7, 6, 6, 6, 6, 7, 6, 6]
    band = strip(lo, hi)
    assert len(band) < L * L - len(band)
    shade(ax, x0, y0, h, band)
    boundary(ax, x0, y0, h, band, L=L)
    bubble = [(8, 9), (9, 9), (9, 10)]
    shade(ax, x0, y0, h, bubble)
    boundary(ax, x0, y0, h, bubble, L=L)
    box_piece(ax, x0, y0, h, 8, 10, 9, 11)
    torus_frame(ax, x0, y0, L, h)
    s = L * h
    ax.text(x0 + s + 0.03, y0 + 2.0 * h, "$C_1$", ha="left", va="center", fontsize=6.6,
            color=RED)
    ax.text(x0 + s + 0.03, y0 + 6.0 * h, "$C_2$", ha="left", va="center", fontsize=6.6,
            color=RED)
    text_block(ax, x0 + s + 0.21, top - 0.27, [
        r"$C_1,C_2$ each wind once",
        r"(class $e_1$); the union",
        "has zero winding.",
        "Least-cardinality",
        "zero-sum group (at",
        "most five parts):",
        ("whole-torus minimum", BLUE),
        ("filling (shaded strip).", BLUE),
        "Zero-winding parts stay",
        ("singletons (dashed).", BOX)], dy=0.112, size=6.0)


def panel_c(ax, top):
    n, h, tau = 5, 0.13, 2
    y0 = top - 0.22 - n * h
    xa, xb = 0.30, 1.30
    old = [(1, 1), (2, 1), (1, 2)]
    f = (2, 2)
    new = old + [f]
    for x0, cells, mark in ((xa, old, True), (xb, new, False)):
        grid(ax, x0, y0, n, n, h)
        shade(ax, x0, y0, h, cells)
        boundary(ax, x0, y0, h, cells)
        face_mark(ax, x0, y0, h, f, label=mark)
        ax.add_patch(Rectangle((x0, y0), n * h, n * h, facecolor="none", edgecolor=FACE,
                               lw=0.9, ls=(0, (2.2, 1.4)), zorder=5))
    arrow(ax, (xa + n * h + 0.08, y0 + n * h / 2), (xb - 0.08, y0 + n * h / 2), color=MUTED)
    ax.text((xa + n * h + xb) / 2, y0 + n * h / 2 + 0.07, "update", ha="center",
            va="bottom", fontsize=5.8, color=MUTED)
    ax.text(xa + n * h / 2, y0 - 0.07, r"$s\in G_\tau$,  $F(s)$", ha="center", va="top",
            fontsize=6.2)
    ax.text(xb + n * h / 2, y0 - 0.07, r"$s+\partial_2 f$,  $F(s+\partial_2 f)$",
            ha="center", va="top", fontsize=6.2)
    ax.text(xb + n * h + 0.06, y0 + n * h - 0.05, "$B_f$", ha="left", va="center",
            fontsize=6.4, color=FACE)
    ax.text(xb + n * h + 0.06, y0 + n * h - 0.20, rf"($\tau={tau}$)", ha="left",
            va="center", fontsize=5.8, color=MUTED)
    text_block(ax, 0.14, y0 - 0.30, [
        r"Affected components stay in $B_f$ (side $2\tau+1<L/2$),",
        r"so $R_f=F(s)+f+F(s+\partial_2 f)$ is closed in $B_f$.",
        (r"$H_2(B_f)=0$, so $R_f\in\mathrm{im}\,\partial_3$: a stabilizer.", BLUE),
        (r"(Here $R_f=0$; in four dimensions, a closed surface.)", MUTED)],
        size=6.1)


def panel_d(ax, top, xl):
    L, h = 9, 0.085
    s = L * h
    y0 = top - 0.22 - s
    xa, xb = xl + 0.22, xl + 0.22 + s + 0.40
    lo = [1] * L
    hi = [5, 6, 6, 5, 5, 6, 6, 5, 5]
    col = 3
    band = strip(lo, hi)
    assert len(band) == 40 and L * L - len(band) == 41
    hi2 = list(hi)
    hi2[col] += 1
    band2 = strip(lo, hi2)
    other = [(x, y) for x in range(L) for y in range(L) if (x, y) not in set(band2)]
    assert len(band2) == 41 and len(other) == 40
    for x0, cells, h_up in ((xa, band, hi), (xb, other, hi2)):
        grid(ax, x0, y0, L, L, h)
        shade(ax, x0, y0, h, cells)
        boundary(ax, x0, y0, h, strip(lo, h_up), L=L, lw=1.3)
        face_mark(ax, x0, y0, h, (col, hi[col]), label=False)
        torus_frame(ax, x0, y0, L, h)
    arrow(ax, (xa + s + 0.07, y0 + s / 2), (xb - 0.07, y0 + s / 2), color=MUTED)
    ax.text((xa + s + xb) / 2, y0 + s / 2 + 0.07, "$f$", ha="center", va="bottom",
            fontsize=6.2, color=FACE)
    ax.text(xa + s / 2, y0 - 0.07, "40 vs 41 faces", ha="center", va="top", fontsize=6.0)
    ax.text(xb + s / 2, y0 - 0.07, "41 vs 40 faces", ha="center", va="top", fontsize=6.0)
    text_block(ax, xl + 0.06, y0 - 0.30, [
        r"Two winding loops at $L=9$: the two strips between",
        r"them differ by one face. A single update $f$ switches",
        "the whole-torus minimum to the other strip, and",
        (r"$R_f$ is a full plane: a logical operator.", RED)], size=6.1)


def draw(output, preview=None):
    configure()
    W, H = 4.8, 3.20
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, W), ylim=(0, H), aspect="equal")
    ax.axis("off")
    top1, top2, xm = H - 0.03, H - 1.40, 2.42
    panel_label(ax, 0.04, top1, "(a)  a zero-winding singleton")
    panel_label(ax, xm, top1, "(b)  a group of winding components")
    panel_label(ax, 0.04, top2, r"(c)  inside $G_\tau$: a stabilizer residue")
    panel_label(ax, xm, top2, r"(d)  outside $G_\tau$: a logical residue")
    panel_a(ax, top1)
    panel_b(ax, top1, xm)
    panel_c(ax, top2)
    panel_d(ax, top2, xm)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "frame_rule.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
