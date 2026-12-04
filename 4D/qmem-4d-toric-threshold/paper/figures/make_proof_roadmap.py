"""Render the proof roadmap: which appendices prove which main-text results.

An arrow X -> Y means that the proof of Y uses a result of X. The edges were read
off the proofs in main.tex. A use that already follows from a chain of drawn
arrows is not drawn again (Sec. 21 -> Cor 3.3 is kept because it carries a separate
result, Corollary 21.2). Uses of boxes in the other panel are written inside the
box. Numbered disks mark external theorems, which the caption lists.
"""
from pathlib import Path
import argparse
import sys

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

from figure_style import INK, MUTED, BLUE, configure, save_pdf

ARROW = "#56677B"
THM_FILL = "#DCE6F0"
PART = {"I": "#EAF2F8", "II": "#EAF4F1", "III": "#F0EDF7", "IV": "#F5EADB"}
PART_EDGE = {"I": "#8FAFCB", "II": "#86B8A9", "III": "#A99BCB", "IV": "#CFAE7E"}

COLS = tuple(0.42 + 0.79 * k for k in range(6))
BW = 0.70
BH = 0.56
TH = 0.46
LINE = 0.098


def span(a, b):
    x0, x1 = COLS[a] - BW / 2, COLS[b] + BW / 2
    return (x0 + x1) / 2, x1 - x0


class Panel:
    def __init__(self, ax):
        self.ax = ax
        self.boxes = {}
        self.texts = []

    def box(self, key, x, y, head, body=(), kind="app", w=BW, h=BH, part=None,
            note=None, marks=(), marks_at="top"):
        ax = self.ax
        if kind == "thm":
            fill, edge, lw = THM_FILL, BLUE, 0.9
        elif kind == "main":
            fill, edge, lw = "white", BLUE, 0.8
        else:
            fill, edge, lw = PART[part], PART_EDGE[part], 0.8
        ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h,
                                    boxstyle="round,pad=0,rounding_size=0.045",
                                    facecolor=fill, edgecolor=edge, linewidth=lw, zorder=3))
        heads = [head] if isinstance(head, str) else list(head)
        rows = [(t, dict(fontsize=6.3, fontweight="bold",
                         color=BLUE if kind != "app" else INK)) for t in heads]
        rows += [(t, dict(fontsize=6.0, color=INK)) for t in body]
        if note:
            rows.append((note, dict(fontsize=5.3, color=MUTED, style="italic")))
        top = y + (len(rows) - 1) * LINE / 2
        for k, (text, style) in enumerate(rows):
            t = ax.text(x, top - k * LINE, text, ha="center", va="center", zorder=4, **style)
            self.texts.append((t, key))
        for k, m in enumerate(marks):
            mx, my = x + w / 2 - 0.055 - 0.115 * k, y + h / 2
            if marks_at == "bottom-left":
                mx, my = x - w / 2 + 0.055 + 0.115 * (len(marks) - 1 - k), y - h / 2
            ax.text(mx, my, str(m), ha="center",
                    va="center", fontsize=4.8, color="white", fontweight="bold", zorder=6,
                    bbox=dict(boxstyle="circle,pad=0.14", facecolor=MUTED,
                              edgecolor="white", linewidth=0.5))
        self.boxes[key] = (x, y, w, h)

    def tag(self, key, x, y, lines):
        """Unboxed italic target, for uses outside the numbered results."""
        for k, text in enumerate(lines):
            self.ax.text(x, y + (len(lines) - 1) * LINE / 2 - k * LINE, text, ha="center",
                         va="center", fontsize=5.6, color=MUTED, style="italic", zorder=4)
        self.boxes[key] = (x, y, 0.6, LINE * len(lines))

    def arrow(self, src, dst, dashed=False, from_side=False):
        sx, sy, sw, sh = self.boxes[src]
        dx, dy, dw, dh = self.boxes[dst]
        if from_side:                     # leave by the right edge, enter from below
            inset = min(0.25, dw / 2 - 0.02)
            p, q = (sx + sw / 2, sy + sh / 4), (dx - dw / 2 + inset, dy - dh / 2)
        elif abs(sy - dy) < 1e-6:
            sgn = 1 if dx > sx else -1
            p, q = (sx + sgn * sw / 2, sy), (dx - sgn * dw / 2, dy)
        else:
            inset = min(0.10, dw / 2 - 0.02)
            qx = max(dx - dw / 2 + inset, min(dx + dw / 2 - inset, sx))
            ps = max(sx - sw / 2 + 0.10, min(sx + sw / 2 - 0.10, dx))
            if abs(qx - sx) < 1e-6:
                ps = sx
            p, q = (ps, sy + sh / 2), (qx, dy - dh / 2)
        self.ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=6.5,
                                          color=ARROW, linewidth=0.75,
                                          linestyle=(0, (2.2, 1.6)) if dashed else "-",
                                          shrinkA=0.6, shrinkB=0.6, zorder=2))


def panel_label(ax, y, text):
    ax.text(COLS[0] - BW / 2, y, text, ha="left", va="center", fontsize=7.0,
            fontweight="bold", color=BLUE)


def panel_a(ax):
    P = Panel(ax)
    yT, yM, yA, yB = 3.02, 2.22, 1.42, 0.62
    x, w = span(0, 2)
    P.box("T31", x, yT, "Theorem 3.1", [r"memory threshold at $w=w_c$"], "thm", w=w, h=TH)
    x, w = span(3, 4)
    P.box("C33", x, yT, "Corollary 3.3", ["threshold for the best encoding"], "thm", w=w, h=TH)
    P.box("S65", COLS[5], yT, "Thm 6.5", ["hot or critical", "sector, KMS"], "main", h=TH)
    P.box("S54", COLS[0], yM, "Thm 5.1", ["ordered-phase", "memory"], "main")
    P.box("S56", COLS[1], yM, ["Thm 5.2", "Cor 5.3"], ["upper scale,", "two-sided"], "main")
    P.box("S61", COLS[2], yM, ["Thm 6.1", "Cor 6.2"], ["polynomial", "hot-side loss"], "main")
    P.box("O", COLS[3], yM, ["§21", "(21.1–21.4)"], ["critical gap,", "loss, protection"], part="III",
          marks=(5, 4, 3), marks_at="bottom-left")
    P.box("S63", COLS[4], yM, ["Thm 6.3", "Cor 6.4"], ["loss for every", "encoding"], "main")
    P.box("P", COLS[5], yM, "§22", ["sectorwise", "KMS relaxation"], part="III",
          note="uses §9, §13, §21")
    P.box("B", COLS[0], yA, ["§8", "(8.1)"], ["finite-torus", "Ising estimate"], part="I", marks=(1,))
    P.box("C", COLS[1], yA, ["§9", "(9.1–9.3)"], ["exact lift,", "converses"], part="I")
    P.box("E", COLS[2], yA, ["§11", "(11.1–11.4)"], ["connections to", "physical loss"], part="I")
    P.box("F", COLS[3], yA, ["§12", "(12.1–12.5)"], ["hot-side", "killed form"], part="I", marks=(5,))
    P.box("G", COLS[4], yA, ["§13", "(13.1–13.12)"], ["killed form to", "any encoding"], part="I")
    P.box("A", COLS[0], yB, ["§7", "(7.1–7.2)"], ["syndrome", "geometry"], part="I",
          note="proves Prop. 2.1", marks=(5,))
    P.box("D", COLS[2], yB, ["§10", "(10.1)"], ["finite-slab", "FK network"], part="I", marks=(2,))
    P.arrow("A", "E", from_side=True)
    for s, d in (("A", "B"), ("B", "S54"), ("S54", "S56"), ("C", "S56"),
                 ("C", "E"), ("D", "E"), ("E", "S61"), ("E", "F"), ("F", "G"),
                 ("G", "S63"), ("G", "O"), ("O", "T31"), ("O", "C33"), ("S56", "T31"),
                 ("S61", "T31"), ("S63", "C33"), ("T31", "C33"), ("P", "S65")):
        P.arrow(s, d)
    panel_label(ax, 3.42, "(a)  Threshold: Parts I and III")
    return P


def panel_b(ax):
    P = Panel(ax)
    yT, yM, yA = 2.12, 1.32, 0.52
    x, w = span(0, 1)
    P.box("T32", x, yT, "Theorem 3.2", [r"exact exponent $2/\xi(w)$"], "thm", w=w, h=TH)
    x, w = span(2, 3)
    P.box("C57", x, yT, "Corollary 5.4", ["64 classical messages"], "main", w=w, h=TH)
    x, w = span(4, 5)
    P.box("T51", x, yT, "Thm 5.5 – Cor 5.7", ["Gibbs-preserving dynamics"], "main", w=w, h=TH,
          note="5.5 also uses §8; 5.7 uses Thm 3.2")
    P.box("J", COLS[0], yM, ["§16", "(16.1–16.3)"], ["static rate,", "protection"], part="II",
          note="also uses §21", marks=(5, 1))
    P.box("K", COLS[1], yM, ["§17", "(17.1–17.8)"], ["thermal relay,", "upper bound"], part="II",
          note="also uses §9")
    P.box("L", COLS[2], yM, "§18", ["channel and", "readout"], part="II")
    P.box("Q", COLS[5], yM, ["§23", "(23.1)"], ["protection of", "thermal frame"], part="IV",
          note="uses §7, §8")
    P.box("I", COLS[0], yA, ["§15", "(15.1)"], ["fillings and", "windings"], part="II",
          note="uses §7, §9")
    P.box("N", COLS[1], yA, "§20", ["subcritical", "Ising tails"], part="II",
          note="uses 16.1", marks=(5, 1))
    P.box("H", COLS[2], yA, ["§14", "(14.1)"], ["source bridge,", "readout"], part="II",
          note="uses §9")
    P.box("M", COLS[4], yA, ["§19", "(19.1–19.4)"], ["explicit", "cold-side bounds"], part="II",
          note="uses §7, §8", marks=(5, 1))
    P.tag("rem", COLS[4], yM, ["quantitative", "remarks, Sec. 5"])
    for s, d in (("J", "T32"), ("K", "T32"), ("J", "K"), ("K", "L"), ("L", "C57"),
                 ("T32", "C57"), ("Q", "T51"), ("I", "J"), ("N", "J"), ("N", "K"),
                 ("H", "K"), ("H", "L")):
        P.arrow(s, d)
    P.arrow("M", "rem", dashed=True)
    panel_label(ax, 2.52, "(b)  Exact exponent and further cold-side results: Parts II and IV")
    return P


def legend(ax, x0=2.60, y0=1.00):
    """Key, drawn in the empty lower-right corner of panel (a)."""
    items = (("Sec. 3 result", THM_FILL, BLUE), ("Sec. 5–6 result", "white", BLUE),
             ("Part I (§7–13)", PART["I"], PART_EDGE["I"]),
             ("Part II (§14–20)", PART["II"], PART_EDGE["II"]),
             ("Part III (§21–22)", PART["III"], PART_EDGE["III"]),
             ("Part IV (§23)", PART["IV"], PART_EDGE["IV"]))
    for k, (name, fill, edge) in enumerate(items):
        x, y = x0 + 1.06 * (k % 2), y0 - 0.17 * (k // 2)
        ax.add_patch(FancyBboxPatch((x, y - 0.045), 0.15, 0.09,
                                    boxstyle="round,pad=0,rounding_size=0.02",
                                    facecolor=fill, edgecolor=edge, linewidth=0.8))
        ax.text(x + 0.21, y, name, ha="left", va="center", fontsize=6.0, color=INK)
    y = y0 - 0.17 * 3
    ax.add_patch(FancyArrowPatch((x0, y), (x0 + 0.15, y), arrowstyle="-|>",
                                 mutation_scale=6.5, color=ARROW, linewidth=0.75))
    ax.text(x0 + 0.21, y, "X → Y: the proof of Y uses X", ha="left", va="center",
            fontsize=6.0, color=INK)
    y -= 0.15
    ax.text(x0 + 0.075, y, "1", ha="center", va="center", fontsize=4.8, color="white",
            fontweight="bold", bbox=dict(boxstyle="circle,pad=0.14", facecolor=MUTED,
                                         edgecolor="white", linewidth=0.5))
    ax.text(x0 + 0.21, y, "external theorem, see caption", ha="left", va="center",
            fontsize=6.0, color=INK)


def check_fit(fig, panels):
    """Report any label wider than its box (so the layout can be adjusted)."""
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    bad = []
    for panel in panels:
        to_disp = panel.ax.transData
        for text, key in panel.texts:
            x, y, w, h = panel.boxes[key]
            (x0, _), (x1, _) = to_disp.transform([(x - w / 2, y), (x + w / 2, y)])
            ext = text.get_window_extent(renderer)
            if ext.x0 < x0 + 1.5 or ext.x1 > x1 - 1.5:
                bad.append(f"{key}: '{text.get_text()}' overflows by "
                           f"{max(x0 + 1.5 - ext.x0, ext.x1 - x1 + 1.5):.1f}px")
    return bad


def draw(output, preview=None):
    configure()
    W, Ha, Hb = 4.8, 3.36, 2.42
    H = Ha + Hb
    fig = plt.figure(figsize=(W, H), facecolor="white")
    panels = []
    for bottom, height, y0, fn in ((Hb, Ha, 0.24, panel_a), (0, Hb, 0.22, panel_b)):
        ax = fig.add_axes((0, bottom / H, 1, height / H))
        ax.set(xlim=(0, W), ylim=(y0, y0 + height))
        ax.axis("off")
        panels.append(fn(ax))
    legend(panels[0].ax)
    for line in check_fit(fig, panels):
        print("fit:", line, file=sys.stderr)
    save_pdf(fig, output)
    if preview:
        fig.savefig(preview, dpi=230)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("output", nargs="?", type=Path, default=here / "proof_roadmap.pdf",
                        help="Path for the output PDF")
    parser.add_argument("--preview", type=Path, default=None,
                        help="Optional PNG preview at 230 dpi")
    args = parser.parse_args()
    draw(args.output, args.preview)
