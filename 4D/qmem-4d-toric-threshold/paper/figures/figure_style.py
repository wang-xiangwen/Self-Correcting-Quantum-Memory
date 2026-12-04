"""Shared typography and vector export for the P1 figures."""

from matplotlib import pyplot as plt


INK = "#192536"
MUTED = "#465568"
BLUE = "#17304F"
TEAL = "#116B68"
PURPLE = "#604790"
SEAM = "#B8642A"
GRID = "#C9D3DE"


def configure():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 7,
        "mathtext.fontset": "stix",
        "pdf.fonttype": 42,
        "text.color": INK,
        "axes.labelcolor": INK,
        "axes.edgecolor": MUTED,
        "xtick.color": MUTED,
        "ytick.color": MUTED,
        "axes.linewidth": 0.65,
        "savefig.facecolor": "white",
    })


def save_pdf(fig, output, title=None):
    metadata = {"CreationDate": None, "ModDate": None}
    if title:
        metadata["Title"] = title
    fig.savefig(output, metadata=metadata)
