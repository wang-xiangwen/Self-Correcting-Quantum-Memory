"""Draw the winding-pair schematic for OSC A."""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

INK = "#192536"
SECONDARY = "#465568"
BLUE = "#17304F"
PURPLE = "#604790"
SEAM = "#6B7E94"
GRID = "#E4EBF1"


def make_figure(output: Path) -> None:
    output.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9,
            "mathtext.fontset": "stix",
            "pdf.fonttype": 42,
            "savefig.facecolor": "white",
            "text.color": INK,
        }
    )
    fig = plt.figure(figsize=(7.0, 2.74), facecolor="white")
    fig.text(0.035, 0.915, "(a)", weight="bold", fontsize=10)
    fig.text(0.082, 0.915, "A legal winding pair", weight="bold", fontsize=10)
    fig.text(0.515, 0.915, "(b)", weight="bold", fontsize=10)
    fig.text(0.562, 0.915, "From winding cost to lifetime", weight="bold", fontsize=10)

    torus = fig.add_axes((0.036, 0.199, 0.445, 0.63))
    torus.set(xlim=(-0.16, 9.9), ylim=(-0.9, 4.9), aspect="auto")
    torus.axis("off")
    torus.add_patch(Rectangle((0.9, 0.50), 8.08, 3.86, facecolor="#FAFCFE", edgecolor=GRID, lw=0.8))
    for x in (0.9, 8.98):
        torus.plot([x, x], [0.50, 4.36], color=SEAM, lw=1, dashes=(3, 2), zorder=3)
    torus.text(4.94, 4.66, "Left and right edges are the same seam", ha="center", fontsize=8.1, color=SECONDARY)
    torus.text(9.28, 3.35, r"$e_1$", va="center", ha="left", fontsize=11, color=PURPLE)
    torus.text(9.28, 1.43, r"$e_1$", va="center", ha="left", fontsize=11, color=PURPLE)
    route_upper = [
        (0.9, 3.35), (1.72, 3.35), (1.72, 3.56), (2.73, 3.56),
        (2.73, 3.28), (3.76, 3.28), (3.76, 3.06), (4.60, 3.06),
        (4.60, 3.35), (6.09, 3.35), (6.09, 3.64), (7.10, 3.64),
        (7.10, 3.35), (8.98, 3.35),
    ]
    route_lower = [
        (0.9, 1.43), (2.12, 1.43), (2.12, 1.15), (3.27, 1.15),
        (3.27, 1.43), (4.75, 1.43), (4.75, 1.73), (5.58, 1.73),
        (5.58, 1.53), (6.70, 1.53), (6.70, 1.30), (7.75, 1.30),
        (7.75, 1.43), (8.98, 1.43),
    ]
    for route in (route_upper, route_lower):
        xs, ys = zip(*route)
        torus.plot(xs, ys, color=PURPLE, lw=2.1, solid_joinstyle="round", zorder=4)
        torus.scatter((xs[0], xs[-1]), (ys[0], ys[-1]), s=25, facecolor="white",
                      edgecolor=PURPLE, linewidth=1.2, zorder=5)
    torus.annotate("", xy=(6.4, 4.23), xytext=(6.4, 2.15),
                   arrowprops={"arrowstyle": "-|>", "color": SEAM, "lw": 1.05,
                               "linestyle": (0, (3, 2))}, zorder=5)
    torus.text(6.58, 4.12, "transverse move", ha="left", va="top",
               color=SECONDARY, fontsize=7.2)
    torus.annotate("", xy=(8.95, 0.05), xytext=(0.94, 0.05),
                   arrowprops={"arrowstyle": "<->", "color": SEAM, "lw": 0.95})
    torus.text(4.94, -0.17, r"axial period $L$", ha="center", va="top", fontsize=8.4, color=SECONDARY)
    fig.text(0.097, 0.135, "Total homology", color=SECONDARY, fontsize=8.9, va="center")
    fig.text(0.252, 0.135, r"$e_1+e_1=0\quad(\mathrm{mod}\ 2)$",
             color=INK, fontsize=11.3, va="center")


    fig.text(0.097, 0.061, r"A single $e_1$ winding has nonzero homology.",
             color=SECONDARY, fontsize=8.2, va="center")

    for head_y, tail_y in ((0.644, 0.696), (0.456, 0.507)):
        fig.add_artist(
            FancyArrowPatch((0.555, tail_y), (0.555, head_y), transform=fig.transFigure,
                            arrowstyle="-|>", color=SEAM, mutation_scale=8, lw=0.9)
        )
    fig.text(0.546, 0.79, "One axial winding", fontsize=8.9, color=SECONDARY)
    fig.text(0.904, 0.773, r"$e^{-L/\xi+o(L)}$", ha="right", fontsize=14, color=BLUE)
    fig.text(0.546, 0.593, "Separated winding pair", fontsize=8.9, color=SECONDARY)
    fig.text(0.904, 0.576, r"$e^{-2L/\xi+o(L)}$", ha="right", fontsize=14, color=BLUE)
    fig.add_artist(
        Rectangle((0.530, 0.119), 0.423, 0.317, transform=fig.transFigure,
                  facecolor="#DEEAF4", edgecolor="none", zorder=-1)
    )
    fig.text(0.546, 0.364, "Matching protection and failure bounds", fontsize=8.8, color=BLUE)
    fig.text(0.546, 0.215, r"$\lim_{L\to\infty}\frac{\ln[\gamma T_{\rm mem}^{X}]}{L}=\frac{2}{\xi(w)}$",
             fontsize=15, color=BLUE)
    fig.text(0.546, 0.059, r"$2/\xi(w)<2w$, the membrane energy estimate",
             fontsize=8.3, color=SECONDARY)

    stem = output / "A_winding_pair"
    fig.savefig(stem.with_suffix(".pdf"), metadata={"Title": "Winding pairs and the exact lifetime exponent",
                                                     "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Output directory for A_winding_pair.pdf")
    make_figure(parser.parse_args().directory)
