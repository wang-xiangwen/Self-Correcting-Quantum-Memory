"""Evaluate the Appendix J bounds or verify the five local flip rates of Eq. (9)."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from math import isclose, log
from pathlib import Path
import sys


def check_exponent_bounds():
    with localcontext() as ctx:
        ctx.prec = 50
        x = Decimal(1) / 8
        z = Decimal(13) / 9
        acosh_z = (z + (z**2 - 1).sqrt()).ln()
        lower = 2 * acosh_z - (Decimal(4093) / 4096).ln() / 2
        rho = 1 + 3 * (8 * x)**4 / 512
        y = x / rho**7
        g = 8 / (1 - 3*y) - 12 / (1 - 2*y) + 6 / (1 - y) - 1
        upper = -2 * (y*g).ln()
        if not (Decimal("1.822326904") <= lower < Decimal("1.822326905")
                and Decimal("2.385431784") <= upper < Decimal("2.385431785")):
            raise ValueError("Evaluation disagrees with the decimal prefixes in the manuscript.")
        print(f"At w = ln(8): lower expression = {lower:.12f}, upper expression = {upper:.12f}")


def check_protocol(protocol):
    import numpy as np
    from dynamics import CSSState, ProposalCTMC, acceptance_probability
    from geometry import Geometry4D

    geometry = Geometry4D(protocol["L"])
    gamma = protocol["gamma"]
    activities = [Fraction(protocol["weights"][key]) for key in ("first", "second")]
    penalties = [-log(x) for x in activities]
    target = 0
    # Each neighboring face flips just its shared edge of the target plaquette.
    neighbors = [next(int(f) for f in geometry.edge_faces[e] if f != target)
                 for e in geometry.face_edges[target]]
    filling = np.zeros(geometry.n_faces, dtype=bool)
    for j in range(5):
        state = CSSState.from_fillings(geometry, filling, filling)
        kernel = ProposalCTMC(geometry, state, *penalties, gamma, np.random.default_rng(0))
        if kernel.total_proposal_rate != 12 * gamma * geometry.L**4:
            raise ValueError("Single-face proposal clock differs from the paper")
        for sector, x in enumerate(activities):
            # x = exp(-w), whereas energy_delta returns the energy increase.
            expected = 1 / (1 + x ** (2*j - 4))
            delta = kernel.energy_delta(sector, target)
            if not isclose(acceptance_probability(delta), float(expected), rel_tol=1e-13):
                raise ValueError(f"{protocol['id']}: heat-bath rate differs at sector={sector}, j={j}")
        if j < 4:
            filling[neighbors[j]] = True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocols", type=Path, help="Directory of exported native protocols")
    args = parser.parse_args()
    if args.protocols is None:
        check_exponent_bounds()
    else:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "model"))
        protocols = sorted(args.protocols.glob("*.json"))
        if not protocols:
            raise ValueError("No registered protocols found")
        for path in protocols:
            check_protocol(json.loads(path.read_text(encoding="utf-8")))
        print(f"Verified Eq. (9) for both sectors and j=0,...,4 in {len(protocols)} protocols.",
              file=sys.stderr)
