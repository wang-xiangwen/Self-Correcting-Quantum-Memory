"""Render Paper A's hot-side proof schematic."""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle

INK = "#192536"
MUTED = "#465568"
BLUE = "#17304F"
TEAL = "#116B68"
PURPLE = "#604790"
PALE = ("#EAF2F8", "#EAF4F1", "#F0EDF7", "#F5EADB")
EDGE = "#BAC9D7"


def draw(output):
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                         "mathtext.fontset": "stix", "pdf.fonttype": 42,
                         "text.color": INK})
    fig = plt.figure(figsize=(7.0, 2.14), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    lefts = (0.025, 0.27, 0.515, 0.76)
    width = 0.214
    titles = ("Open paths", "Physical face flips", "Source decay", "Channel bound")
    feet = ("Auxiliary FK network", "Only the moving strip\nis recorded",
            r"Residual term from $p_L$", "Bounds every\nfinal recovery")
    for i, x in enumerate(lefts):
        ax.add_patch(FancyBboxPatch((x, .12), width, .76, boxstyle="round,pad=0.001,rounding_size=.012",
                                    facecolor=PALE[i], edgecolor="none"))
        ax.text(x + width / 2, .76, titles[i], ha="center", va="center", fontsize=9, fontweight="bold")
        ax.text(x + width / 2, .23, feet[i], ha="center", va="center", fontsize=7.6, color=MUTED)
        if i + 1 < len(lefts):
            ax.add_patch(FancyArrowPatch((x + width + .003, .50), (lefts[i+1] - .003, .50),
                                         arrowstyle="-|>", color=MUTED, lw=1, mutation_scale=8))
    x = lefts[0] + .04
    xs = [x + .043 * col for col in (0, 1, 2, 3)]
    ys = [.36, .48, .60]
    for i in range(3):
        for y in ys:
            ax.plot(xs[i:i+2], (y, y), color=EDGE, lw=.75)
    for v in xs:
        ax.plot((v, v), (ys[0], ys[-1]), color=EDGE, lw=.75)
    path = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)]
    ax.plot([xs[i] for i,j in path], [ys[j] for i,j in path], color=BLUE, lw=2)
    for i,j in path:
        ax.scatter(xs[i], ys[j], s=10, color=BLUE, zorder=3)

    x = lefts[1] + .039
    for i in range(4):
        for j in range(3):
            face = "#6AAA9F" if i == 2 else ("#CBE3DE" if i < 2 else "#F8FCFB")
            ax.add_patch(Rectangle((x + .034 * i, .353 + .075 * j), .033, .073,
                                   facecolor=face, edgecolor=TEAL, linewidth=.45))

    mid = lefts[2] + width/2
    ax.text(mid, .575, r"$\|h_t\|_{2,\nu}^2\leq$", fontsize=12, ha="center", va="center", color=PURPLE)
    ax.text(mid, .435, r"$(d-1)e^{-2\Gamma_L t}$", fontsize=11, ha="center", va="center", color=INK)
    ax.text(mid, .335, r"$+\,3d^2p_L$", fontsize=11, ha="center", va="center", color=INK)

    mid = lefts[3] + width/2
    ax.text(mid, .52, r"$\Phi_t\ \approx\ \mathcal{R}_{\rho_w}$", ha="center", va="center", fontsize=15, color=BLUE)
    fig.savefig(output, metadata={"Title": "Hot-side proof for the prescribed thermal frame",
                                 "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path, help="Path for the output PDF")
    args = parser.parse_args()
    draw(args.output)
