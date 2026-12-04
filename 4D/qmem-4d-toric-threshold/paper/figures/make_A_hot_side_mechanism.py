"""Render Paper A's hot-side proof schematic."""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

from figure_style import BLUE, GRID, INK, MUTED, PURPLE, TEAL, configure, save_pdf

PALE = ("#EAF2F8", "#EAF4F1", "#F0EDF7", "#F5EADB")
EDGE = ("#8FAFCB", "#86B8A9", "#A99BCB", "#CFAE7E")


def draw(output):
    configure()
    fig = plt.figure(figsize=(4.8, 1.65), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    lefts = (0.025, 0.27, 0.515, 0.76)
    width = 0.214
    titles = ("Open paths", "Physical face flips", "Source decay", "Channel bound")
    feet = ("Auxiliary FK network", "Record the moving\nstrip", r"Residual from $p_L$",
            "Initialized\nthermal frame")
    for i, x in enumerate(lefts):
        ax.add_patch(Rectangle((x, .12), width, .76, facecolor=PALE[i],
                               edgecolor=EDGE[i], linewidth=.65))
        ax.text(x + width / 2, .76, titles[i], ha="center", va="center", fontsize=6.9,
                fontweight="bold", color=BLUE)
        ax.text(x + width / 2, .23, feet[i], ha="center", va="center", fontsize=6.0, color=MUTED)
        if i + 1 < len(lefts):
            ax.add_patch(FancyArrowPatch((x + width + .003, .50), (lefts[i+1] - .003, .50),
                                         arrowstyle="-|>", color=MUTED, lw=.7, mutation_scale=6))
    x = lefts[0] + .04
    xs = [x + .043 * col for col in (0, 1, 2, 3)]
    ys = [.36, .48, .60]
    for i in range(3):
        for y in ys:
            ax.plot(xs[i:i+2], (y, y), color=GRID, lw=.65)
    for v in xs:
        ax.plot((v, v), (ys[0], ys[-1]), color=GRID, lw=.65)
    path = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)]
    ax.plot([xs[i] for i,j in path], [ys[j] for i,j in path], color=TEAL, lw=1.5)
    for i,j in path:
        ax.scatter(xs[i], ys[j], s=8, color=TEAL, zorder=3)

    x = lefts[1] + .039
    for i in range(4):
        for j in range(3):
            face = "#6AAA9F" if i == 2 else ("#CBE3DE" if i < 2 else "#F8FCFB")
            ax.add_patch(Rectangle((x + .034 * i, .353 + .075 * j), .033, .073,
                                   facecolor=face, edgecolor=TEAL, linewidth=.45))

    mid = lefts[2] + width/2
    ax.text(mid, .575, r"$\|h_t\|_{2,\nu}^2\leq$", fontsize=9.0, ha="center", va="center", color=PURPLE)
    ax.text(mid, .435, r"$(d-1)e^{-2\Gamma_L t}$", fontsize=8.2, ha="center", va="center", color=INK)
    ax.text(mid, .335, r"$+\,3d^2p_L$", fontsize=8.2, ha="center", va="center", color=INK)

    mid = lefts[3] + width/2
    ax.text(mid, .52, r"$\Phi_t\ \approx\ \mathcal{R}_{\rho_w}$", ha="center", va="center", fontsize=10.4, color=BLUE)
    save_pdf(fig, output, "Hot-side proof for the prescribed thermal frame")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path, help="Path for the output PDF")
    args = parser.parse_args()
    draw(args.output)
