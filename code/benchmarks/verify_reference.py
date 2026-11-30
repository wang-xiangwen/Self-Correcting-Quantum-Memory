"""Recompute A/T2 finite transfer data and validate the one-qubit hot evidence."""

from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from hot_reference import REGISTRATION
from static_tube import IsingTube, benchmark


def exact_ring_reference(x):
    """Direct signed spin sums on three layers of a three-vertex transverse star."""
    d = (1 + x).numerator * (1 - x).denominator
    p = (1 - x).numerator * (1 + x).denominator
    partitions = [0, 0]
    for spins in product((0, 1), repeat=9):
        transverse = sum(spins[3 * j] != spins[3 * j + leaf] for j in range(3) for leaf in (1, 2))
        bulk = sum(spins[i] != spins[i + 3] for i in range(6))
        seam = sum(spins[i] != spins[i + 6] for i in range(3))
        for which, mismatch in enumerate((seam, 3 - seam)):
            down = transverse + bulk + mismatch
            partitions[which] += p ** down * d ** (15 - down)
    z, twisted = partitions
    return Fraction(z - twisted, z + twisted)


def verify_transfer():
    original = json.loads((ROOT / "static_tube_results.json").read_text(encoding="utf-8"))
    current = benchmark()
    for record in (original, current):
        for row in record["rows"]:
            row.pop("wall_seconds")
    if current != original:
        raise ValueError("stored rational transfer calculation differs from replay")
    for x in (Fraction(1, 8), Fraction(13, 100), Fraction(29, 200)):
        if IsingTube(x, leaves=2).ring_ratios((3,))[3] != exact_ring_reference(x):
            raise ValueError("independent transverse-ring spin sum differs from the seam transfer")
    return {"status": "VERIFIED", "replayed_activities": len(current["rows"]),
            "exact_regressions": current["self_checks"] + 3}


def verify_hot():
    result = json.loads((ROOT / "hot_reference_results.json").read_text(encoding="utf-8"))
    cfg = result["registration"]
    trajectories = result["trajectories"]
    grid = cfg["gamma_t"]
    n = cfg["N"]
    if cfg != REGISTRATION or [row["trajectory"] for row in trajectories] != list(range(n)):
        raise ValueError("hot registration or trajectory index changed")
    if [row["gamma_t"] for row in result["rows"]] != grid:
        raise ValueError("hot time grid changed")
    for row in trajectories:
        labels = row["labels"]
        if len(labels) != len(grid) or any(label not in (-1, 0, 1, 2, 3) for label in labels):
            raise ValueError("invalid one-qubit label")
        if (not 0 <= row["accepted"] <= row["proposals"] <= cfg["max_proposals_per_trajectory"]
                or row["status"] == "COMPLETE" and (labels[0] != 0 or -1 in labels)):
            raise ValueError("invalid native counters or initial identity")
    confidence = 0.99
    radius = math.sqrt(math.log(2 * len(grid) / (1 - confidence)) / (2 * n))
    for col, row in enumerate(result["rows"]):
        labels = [item["labels"][col] for item in trajectories]
        counts = [labels.count(i) for i in range(4)]
        failures = sum(counts[1:])
        unknown = labels.count(-1)
        interval = [2 * max(0.0, failures / n - radius), 2 * min(1.0, (failures + unknown) / n + radius)]
        if (counts != row["counts_I_Z_X_Y"] or failures != row["known_failures"] or unknown != row["unknown"]
                or n != row["N"] or interval != row["fixed_frame_diamond_interval"]):
            raise ValueError(f"hot interval or raw counts differ at column {col}")
    return {"status": "VERIFIED", "trajectories": n,
            "known_label_slots": sum(n - row["unknown"] for row in result["rows"]),
            "proposals": sum(row["proposals"] for row in trajectories),
            "last_counts_I_Z_X_Y": result["rows"][-1]["counts_I_Z_X_Y"]}


if __name__ == "__main__":
    print(json.dumps({"transfer": verify_transfer(), "hot": verify_hot()}, indent=2))
