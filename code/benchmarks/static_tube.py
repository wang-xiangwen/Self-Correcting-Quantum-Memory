"""Exact rational Ising transfer calculations for the A/T2 winding-rate inputs."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from time import perf_counter


class IsingTube:
    """One longitudinal coordinate and an open transverse star embedded in Z^3."""

    def __init__(self, x, leaves=6):
        if not 0 < x < 1 or not 0 <= leaves <= 6:
            raise ValueError("require 0 < x < 1 and an embeddable transverse star")
        self.vertices = leaves + 1
        self.states = 1 << self.vertices
        disagreement = (1 - x) / (1 + x)
        self.p = disagreement.numerator
        self.d = disagreement.denominator
        self.weights = []
        for state in range(self.states):
            center = state & 1
            disagreements = (state >> 1).bit_count()
            if center:
                disagreements = leaves - disagreements
            self.weights.append(self.p ** disagreements * self.d ** (leaves - disagreements))

    def longitudinal(self, vector):
        """Apply the product of the two-spin longitudinal transfer matrices."""
        result = vector.copy()
        for bit in range(self.vertices):
            step = 1 << bit
            for block in range(0, self.states, 2 * step):
                for i in range(block, block + step):
                    j = i + step
                    a, b = result[i], result[j]
                    result[i] = self.d * a + self.p * b
                    result[j] = self.p * a + self.d * b
        return result

    def advance(self, vector):
        return [value * weight for value, weight in zip(self.longitudinal(vector), self.weights)]

    def open_correlations(self, lengths):
        unsigned = self.weights.copy()
        signed = [weight if state & 1 == 0 else -weight for state, weight in enumerate(unsigned)]
        selected = set(lengths)
        values = {}
        for n in range(1, max(selected) + 1):
            unsigned = self.advance(unsigned)
            signed = self.advance(signed)
            if n in selected:
                numerator = sum(value if state & 1 == 0 else -value for state, value in enumerate(signed))
                values[n] = Fraction(numerator, sum(unsigned))
        return values

    def ring_ratios(self, lengths):
        """Periodic versus spin-flipped seam, with only axial homology."""
        selected = set(lengths)
        if min(selected) < 3:
            raise ValueError("the longitudinal ring must be a simple graph")
        partitions = {L: [0, 0] for L in selected}
        flip = self.states - 1
        for first in range(self.states):
            state = [0] * self.states
            state[first] = self.weights[first]
            for n in range(1, max(selected)):
                state = self.advance(state)
                if n + 1 in selected:
                    final = self.longitudinal(state)
                    partitions[n + 1][0] += final[first]
                    partitions[n + 1][1] += final[first ^ flip]
        return {L: Fraction(periodic - twisted, periodic + twisted)
                for L, (periodic, twisted) in partitions.items()}


def brute_open_two_layers(tube):
    """Independent spin sum for one longitudinal bond and a transverse star."""
    denominator = numerator = 0
    leaves = tube.vertices - 1
    for spins in product((0, 1), repeat=2 * tube.vertices):
        disagreements = sum(spins[i] != spins[i + tube.vertices] for i in range(tube.vertices))
        for start in (0, tube.vertices):
            disagreements += sum(spins[start] != spins[start + j] for j in range(1, leaves + 1))
        edges = 2 * leaves + tube.vertices
        weight = tube.p ** disagreements * tube.d ** (edges - disagreements)
        denominator += weight
        numerator += weight if spins[0] == spins[tube.vertices] else -weight
    return Fraction(numerator, denominator)


def self_check():
    checks = 0
    for x in (Fraction(1, 8), Fraction(13, 100), Fraction(29, 200)):
        chain = IsingTube(x, leaves=0)
        for n, value in chain.open_correlations((1, 2, 3, 4)).items():
            if value != x ** n:
                raise AssertionError("open-chain exact regression failed")
            checks += 1
        for L, value in chain.ring_ratios((3, 4, 5, 6)).items():
            if value != x ** L:
                raise AssertionError("ring twist exact regression failed")
            checks += 1
        star = IsingTube(x)
        if star.open_correlations((1,))[1] != brute_open_two_layers(star):
            raise AssertionError("two-layer direct spin sum disagrees with transfer")
        checks += 1
    return checks


def decimal_fraction(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def rate_row(length, value, rate_field):
    if not 0 < value < 1:
        raise ArithmeticError("expected a strictly positive nontrivial graph ratio")
    return {
        "length": length,
        "numerator": str(value.numerator),
        "denominator": str(value.denominator),
        rate_field: str(-2 * decimal_fraction(value).ln() / length),
    }


def benchmark():
    checks = self_check()
    rows = []
    with localcontext() as context:
        context.prec = 35
        for x in map(Fraction, ("1/10", "1/8", "13/100", "29/200", "3/20")):
            started = perf_counter()
            tube = IsingTube(x)
            open_values = tube.open_correlations((1, 2, 4, 8, 16))
            ring_values = tube.ring_ratios((3, 4, 5, 6, 8))
            rows.append({
                "x": str(x),
                "w": str(-decimal_fraction(x).ln()),
                "open": [rate_row(n, g, "variational_upper_2m_if_strict_cold") for n, g in open_values.items()],
                "ring": [rate_row(L, r, "finite_ring_minus_2log_R_over_L") for L, r in ring_values.items()],
                "wall_seconds": perf_counter() - started,
            })
    return {
        "status": "EXACT_FINITE_GRAPH_CHECKS_PASSED",
        "self_checks": checks,
        "scope": (
            "Open star tubes are subgraphs of the T2 variational boxes. Their upper "
            "certificates apply at fixed strict-cold w. The finite axial rings have free "
            "transverse boundary and give diagnostics for the winding identity."
        ),
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    record = benchmark()
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(record, stream, indent=2, allow_nan=False)
        stream.write("\n")
    print(f"{record['status']}: {record['self_checks']} exact cross-checks, {len(record['rows'])} activities")


if __name__ == "__main__":
    main()
