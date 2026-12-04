"""Draw the winding-pair schematic for OSC A."""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

from figure_style import BLUE, GRID, INK, MUTED, SEAM, TEAL, configure, save_pdf


def make_figure(output: Path) -> None:
    output.mkdir(parents=True, exist_ok=True)
    configure()
    fig = plt.figure(figsize=(4.8, 2.25), facecolor="white")
    fig.text(.035, .92, "(a) A legal winding pair", weight="bold", fontsize=7, color=BLUE)
    fig.text(.515, .92, "(b) From winding cost to lifetime", weight="bold", fontsize=7, color=BLUE)

    torus = fig.add_axes((0.036, 0.199, 0.445, 0.63))
    torus.set(xlim=(-0.16, 9.9), ylim=(-0.9, 4.9), aspect="auto")
    torus.axis("off")
    torus.add_patch(Rectangle((0.9, 0.50), 8.08, 3.86, facecolor="#F7FAFC", edgecolor=GRID, lw=.65))
    for x in (0.9, 8.98):
        torus.plot([x, x], [0.50, 4.36], color=SEAM, lw=.7, dashes=(3, 2), zorder=3)
    torus.text(4.94, 4.66, "Left and right edges are identified", ha="center", fontsize=6.1, color=MUTED)
    torus.text(9.19, 3.35, r"$e_1$", va="center", ha="left", fontsize=7.5, color=TEAL)
    torus.text(9.19, 1.43, r"$e_1$", va="center", ha="left", fontsize=7.5, color=TEAL)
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
        torus.plot(xs, ys, color=TEAL, lw=1.5, solid_joinstyle="round", zorder=4)
        torus.scatter((xs[0], xs[-1]), (ys[0], ys[-1]), s=13, facecolor="white",
                      edgecolor=TEAL, linewidth=.85, zorder=5)
    torus.annotate("", xy=(6.4, 4.23), xytext=(6.4, 2.15),
                   arrowprops={"arrowstyle": "-|>", "color": SEAM, "lw": .75,
                               "linestyle": (0, (3, 2))}, zorder=5)
    torus.text(6.25, 4.13, "transverse move", ha="right", va="top",
               color=SEAM, fontsize=5.75)
    torus.annotate("", xy=(8.95, 0.05), xytext=(0.94, 0.05),
                   arrowprops={"arrowstyle": "<->", "color": SEAM, "lw": .7})
    torus.text(4.94, -0.17, r"axial period $L$", ha="center", va="top", fontsize=6.1, color=MUTED)
    fig.text(.074, .146, "Total homology", color=MUTED, fontsize=6.3, va="center")
    fig.text(.228, .146, r"$e_1+e_1=0\quad(\mathrm{mod}\ 2)$",
             color=INK, fontsize=8.2, va="center")


    fig.text(.074, .068, r"A single $e_1$ winding has nonzero homology.",
             color=MUTED, fontsize=6.05, va="center")

    for head_y, tail_y in ((0.644, 0.696), (0.456, 0.507)):
        fig.add_artist(
            FancyArrowPatch((0.555, tail_y), (0.555, head_y), transform=fig.transFigure,
                            arrowstyle="-|>", color=MUTED, mutation_scale=6, lw=.7)
        )
    fig.text(.546, .79, "One axial winding", fontsize=6.4, color=MUTED)
    fig.text(.936, .777, r"$e^{-L/\xi+o(L)}$", ha="right", fontsize=10, color=BLUE)
    fig.text(.546, .593, "Separated winding pair", fontsize=6.4, color=MUTED)
    fig.text(.936, .580, r"$e^{-2L/\xi+o(L)}$", ha="right", fontsize=10, color=BLUE)
    fig.add_artist(
        Rectangle((0.530, 0.119), 0.423, 0.317, transform=fig.transFigure,
                  facecolor="#EAF2F8", edgecolor="#8FAFCB", lw=.65, zorder=-1)
    )
    fig.text(.546, .364, "Matching protection and failure bounds", fontsize=6.35, color=BLUE)
    fig.text(0.546, 0.215, r"$\lim_{L\to\infty}\frac{\ln[\gamma T_{\rm mem}^{X}]}{L}=\frac{2}{\xi(w)}$",
             fontsize=10.5, color=BLUE)
    fig.text(.546, .064, r"$2/\xi(w)<2w$, the membrane energy estimate",
             fontsize=6.05, color=MUTED)

    stem = output / "A_winding_pair"
    save_pdf(fig, stem.with_suffix(".pdf"), "Winding pairs and the exact lifetime exponent")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Output directory for A_winding_pair.pdf")
    make_figure(parser.parse_args().directory)
