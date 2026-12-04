"""Render the storage protocol of Sec. 2 as a circuit-style block diagram.

The logical input A (six qubits) may be entangled with an untouched reference
R. The thermal frame E_D draws a legal syndrome from its Gibbs law and applies
the fixed correction; the native single-face KMS bath acts for time t; one
final recovery D is applied. The error is the unhalved diamond distance to the
identity channel, and T_mem is the first exit time from tolerance epsilon.
"""
from pathlib import Path
import argparse

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

from figure_style import INK, MUTED, BLUE, PURPLE, configure, save_pdf

FILL = {"enc": "#EAF2F8", "bath": "#F5EADB", "dec": "#EAF4F1"}
EDGE = {"enc": "#8FAFCB", "bath": "#CFAE7E", "dec": "#86B8A9"}
WIRE = "#56677B"


def block(ax, x0, x1, y0, y1, kind, head, lines, sub=None):
    ax.add_patch(FancyBboxPatch((x0, y0), x1 - x0, y1 - y0,
                                boxstyle="round,pad=0,rounding_size=0.05",
                                facecolor=FILL[kind], edgecolor=EDGE[kind], lw=0.9, zorder=3))
    xc = (x0 + x1) / 2
    ax.text(xc, y1 - 0.11, head, ha="center", va="center", fontsize=7.0,
            fontweight="bold", color=BLUE, zorder=4)
    for k, line in enumerate(lines):
        ax.text(xc, y1 - 0.30 - 0.155 * k, line, ha="center", va="center", fontsize=6.4,
                color=INK, zorder=4)
    if sub:
        ax.text(xc, y0 - 0.11, sub, ha="center", va="center", fontsize=5.9,
                color=MUTED, style="italic", zorder=4)


def wire(ax, x0, x1, y, lw=1.1, style="-"):
    ax.plot([x0, x1], [y, y], color=WIRE, lw=lw, ls=style, zorder=1, solid_capstyle="butt")


def draw(output, preview=None):
    configure()
    W, H = 4.8, 2.02
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, W), ylim=(0, H))
    ax.axis("off")

    yA, yR = 1.28, 0.72
    # entangled input A R
    ax.text(0.10, (yA + yR) / 2, r"$\psi_{AR}$", ha="center", va="center", fontsize=8)
    ax.plot([0.24, 0.30, 0.30, 0.24], [yA, yA, yR, yR], color=WIRE, lw=0.8)
    ax.plot([0.30, 0.36], [(yA + yR) / 2] * 2, color=WIRE, lw=0.8)
    wire(ax, 0.24, 4.30, yR, lw=0.8, style=(0, (3, 1.6)))
    ax.text(0.40, yR - 0.10, r"reference $R$ (arbitrary, untouched)", fontsize=5.9,
            color=MUTED, va="top")
    wire(ax, 0.24, 0.66, yA)
    ax.text(0.46, yA + 0.08, r"$A\cong\mathbb{C}^{64}$", fontsize=6.4, ha="center", va="bottom")

    block(ax, 0.66, 1.60, yA - 0.33, yA + 0.43, "enc", r"thermal frame $\mathcal{E}_D$",
          [r"$s\sim\pi_{\mathbf{w}}(s)\propto e^{-\mathbf{w}\cdot s}$",
           r"$\sigma\mapsto D_sV\sigma V^{\dagger}D_s^{\dagger}$",
           r"$\mathcal{E}_D(I/64)=\rho_{\mathbf{w}}$"])
    wire(ax, 1.60, 1.96, yA, lw=2.2)
    ax.text(1.78, yA + 0.08, r"$6L^4$", fontsize=6.2, ha="center", va="bottom")
    ax.text(1.78, yA - 0.08, "qubits", fontsize=5.9, ha="center", va="top", color=MUTED)

    block(ax, 1.96, 3.14, yA - 0.33, yA + 0.43, "bath", r"native bath $e^{t\mathcal{L}}$",
          [r"single-face $X_f,\,Z_f$ couplings",
           r"KMS: $r_a(-\omega)=e^{-\omega}r_a(\omega)$",
           r"$g\leq r_a(\omega)\leq\gamma_0$"],
          sub=r"cap $\gamma_0$ always; floor $g$ only for upper bounds")
    wire(ax, 3.14, 3.34, yA, lw=2.2)

    block(ax, 3.34, 4.22, yA - 0.33, yA + 0.43, "dec", r"recovery $\mathcal{D}$",
          [r"geometric $\mathcal{D}_D$", r"read $s$, invert $D_sV$",
           r"or optimal $\mathcal{D}_t$"])
    wire(ax, 4.22, 4.30, yA)
    ax.plot([4.30, 4.36, 4.36, 4.30], [yA, yA, yR, yR], color=WIRE, lw=0.8)
    ax.text(4.41, (yA + yR) / 2, r"$\approx\psi_{AR}$", ha="left", va="center", fontsize=8)

    # storage clock
    ax.add_patch(FancyArrowPatch((1.99, yA + 0.56), (3.11, yA + 0.56), arrowstyle="-|>",
                                 mutation_scale=6.5, color=PURPLE, lw=0.8))
    ax.text(2.55, yA + 0.63, r"storage time $t\geq0$, native clock; preparation not counted",
            ha="center", va="bottom", fontsize=5.9, color=PURPLE)

    ax.text(0.10, 0.36,
            r"$\epsilon^{\mathcal{D}}(t)=\Vert\mathcal{D}e^{t\mathcal{L}}\mathcal{E}_D-"
            r"\mathrm{id}_{64}\Vert_{\diamond}$" "  (unhalved, any reference)",
            ha="left", va="center", fontsize=7)
    ax.text(0.10, 0.13,
            r"$T_{\rm mem}^{\mathcal{D}}(L;\varepsilon)=\sup\{T\geq0:\ "
            r"\epsilon^{\mathcal{D}}(t)\leq\varepsilon\ \ \mathrm{for\ all}\ t\in[0,T]\}$,"
            r"$\quad 0<\varepsilon<2(1-1/4096)$",
            ha="left", va="center", fontsize=7)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "storage_protocol.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
