"""Render the lifetime-exponent phase diagram (proposed replacement for Fig. 1).

Vertical axis: lim L^{-1} ln(gamma T) at fixed w. It is zero for w <= w_c
(Theorem 3.1, items 2 and 3) and equals 2/xi(w) for w > w_c (Theorem 3.2).

Only the shaded band is quantitative. For w >= ln 8 it lies between the lower
certificates of Section 16, max{eta_sharp(x), 2 z_nb(x)}, and the static upper
certificate -2 ln[y_* g(y_*)] of Eq. (sr:eq:monotone-upper); x = e^{-w}. At
w = ln 8 these are 1.8223... and 2.3854.... The curve between w_c and ln 8 is a
sketch of the (w - w_c)^{1/2+o(1)} onset, and the position of w_c on the axis is
schematic: no numerical value of K_c is used.
"""
from pathlib import Path
from math import acosh, exp, log
import argparse

import matplotlib

matplotlib.use("Agg")
import numpy as np
from matplotlib import pyplot as plt

from figure_style import INK, MUTED, BLUE, configure, save_pdf

COLD = "#2F6690"
HOT = "#B8642A"
PHASEHOT = "#FBEDDC"
PHASECOLD = "#E3EFF6"

W_C = 1.91            # drawing position only (schematic)
W8 = log(8.0)
W_MIN, W_MAX = 1.40, 3.50


def lower(w):
    x = exp(-w)
    eta = 2 * acosh(13 / 9) - 0.5 * log(4093 / 4096) - 2 * log(8 * x)
    znb = 2 * acosh((1 / x + 7 * x - 6) / 2)
    return max(eta, znb)


def upper(w):
    x = exp(-w)
    rho = 1 + 3 * (8 * x) ** 4 / 512
    y = x * rho ** -7
    g = 8 / (1 - 3 * y) - 12 / (1 - 2 * y) + 6 / (1 - y) - 1
    return -2 * log(y * g)


def draw(output, preview=None):
    configure()
    fig, ax = plt.subplots(figsize=(4.8, 2.55))
    fig.subplots_adjust(left=0.105, right=0.985, bottom=0.15, top=0.97)
    ymax = 7.4
    ax.axvspan(W_MIN, W_C, color=PHASEHOT, zorder=0, lw=0)
    ax.axvspan(W_C, W_MAX, color=PHASECOLD, zorder=0, lw=0)

    w = np.linspace(W_MIN, W_MAX, 200)
    ax.plot(w, 2 * w, color=MUTED, lw=0.8, ls=(0, (4, 2)), zorder=2)
    ax.text(2.62, 2 * 2.62 + 0.28, r"$2w$  (membrane energy estimate)", rotation=0,
            ha="left", va="bottom", fontsize=6.6, color=MUTED)

    ax.plot([W_MIN, W_C], [0, 0], color=HOT, lw=2.2, solid_capstyle="butt", zorder=3)

    amp = 2.10 / (W8 - W_C) ** 0.5
    ws = np.linspace(W_C, W8, 80)
    ax.plot(ws, amp * (ws - W_C) ** 0.5, color=COLD, lw=1.0, ls=(0, (2.5, 1.5)), zorder=3)

    wb = np.linspace(W8, W_MAX, 300)
    lo = np.array([lower(v) for v in wb])
    hi = np.array([upper(v) for v in wb])
    ax.fill_between(wb, lo, hi, color=COLD, alpha=0.45, lw=0, zorder=3)
    ax.plot(wb, lo, color=COLD, lw=0.6, zorder=4)
    ax.plot(wb, hi, color=COLD, lw=0.6, zorder=4)
    ax.plot([W8, W8], [lower(W8), upper(W8)], color=BLUE, lw=1.0, zorder=5)
    for v in (lower(W8), upper(W8)):
        ax.plot([W8 - 0.025, W8 + 0.025], [v, v], color=BLUE, lw=1.0, zorder=5)
    ax.plot([W_C], [0], marker="o", ms=4.2, mfc="white", mec=INK, mew=0.9, zorder=6)

    ax.text(1.44, 6.85, "hot side", fontsize=7.2, fontweight="bold", color=HOT, va="top")
    ax.text(1.44, 6.15, r"$\gamma T\leq C\,L^{C_{\rm pol}}$", fontsize=7, va="top")
    ax.text(1.44, 5.45, "polynomial loss,", fontsize=6.4, color=MUTED, va="top")
    ax.text(1.44, 4.95, "every encoding", fontsize=6.4, color=MUTED, va="top")
    ax.annotate(r"$w=w_c$:  $\gamma T\leq e^{C\sqrt{L\log L}}$", xy=(W_C, 0.05),
                xytext=(1.44, 1.55), fontsize=6.6, va="center",
                arrowprops=dict(arrowstyle="-|>", color=INK, lw=0.6, mutation_scale=6,
                                shrinkA=1, shrinkB=3))
    ax.text(3.46, 0.55, "cold side", fontsize=7.2, fontweight="bold", color=COLD,
            ha="right", va="bottom")
    ax.text(3.46, 0.12, r"$\gamma T=e^{(2/\xi+o(1))L}$", fontsize=7, ha="right", va="bottom")
    ax.annotate(r"$2/\xi(w)$", xy=(3.10, lower(3.10) - 0.05), xytext=(3.20, 4.25), fontsize=7.2,
                color=COLD, ha="left",
                arrowprops=dict(arrowstyle="-", color=COLD, lw=0.6, shrinkA=0, shrinkB=1))
    ax.text(2.21, 1.86, r"$1.822\leq 2/\xi\leq 2.386$" "\n" r"at $w=\ln 8$", fontsize=6.4,
            ha="left", va="center", color=BLUE, linespacing=1.25)
    ax.annotate(r"$(w-w_c)^{1/2+o(1)}$", xy=(W_C + 0.045, amp * 0.045 ** 0.5),
                xytext=(2.03, 0.62), fontsize=6.6, ha="left", va="center", color=COLD,
                arrowprops=dict(arrowstyle="-", color=COLD, lw=0.6, shrinkA=1, shrinkB=1))

    ax.set_xlim(W_MIN, W_MAX)
    ax.set_ylim(-0.25, ymax)
    ax.set_xticks([W_C, W8, 2.5, 3.0, 3.5])
    ax.set_xticklabels([r"$w_c$", r"$\ln 8$", r"$2.5$", r"$3$", r"$3.5$"])
    ax.set_yticks([0, 2, 4, 6], [r"$0$", r"$2$", r"$4$", r"$6$"])
    ax.set_xlabel(r"check penalty  $w=2\beta J$", labelpad=2)
    ax.set_ylabel(r"$\lim_{L\to\infty}\,L^{-1}\ln(\gamma T)$", labelpad=3)
    ax.tick_params(length=2.5, width=0.6, labelsize=6.6, pad=2)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_linewidth(0.6)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "phase_diagram.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
