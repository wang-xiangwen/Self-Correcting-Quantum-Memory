"""4D native heat bath with a feasible GF(2) section, for the one-qubit hot-side scope."""

import argparse
from fractions import Fraction
import json
from math import log
from pathlib import Path
import sys
from time import perf_counter


REGISTRATION = {
    "L": 5, "x": "1/4", "gamma": 1.0, "seed": 202611120417,
    "N": 24, "gamma_t": [0, 0.0078125, 0.015625, 0.03125, 0.0625, 0.125, 0.25, 0.5, 1],
    "max_proposals_per_trajectory": 23524, "max_cftp_updates_per_sector": 16000000,
    "max_random_words_per_sector": 32000000,
}


def benchmark():
    import numpy as np
    from coset_algebra import feasible_fill
    from dynamics import CSSState, ProposalCTMC
    from exact_sampling import RationalFKCFTP
    from geometry import Geometry4D
    from observables import probability_interval

    config = REGISTRATION
    g = Geometry4D(config["L"])
    candidates = tuple(range(g.n_faces))
    primal = (0, 1)
    dual = (2, 3)
    zbit = g.face_orientations.index(primal)
    xbit = g.face_orientations.index(dual)
    zsheet = g.coordinate_membrane(primal)
    xsheet = g.coordinate_membrane(dual)
    if (g.homology(zsheet) != 1 << zbit or g.homology(xsheet) != 1 << xbit
            or np.count_nonzero(zsheet[g.dual_to_physical[xsheet]]) % 2 != 1):
        raise ValueError("selected primal and dual membranes are not a logical Pauli pair")

    def fill(syndrome):
        selected = feasible_fill(g, np.flatnonzero(syndrome), candidates)
        vector = np.zeros(g.n_faces, dtype=np.bool_)
        vector[list(selected)] = True
        return vector

    x = Fraction(config["x"])
    w = -log(float(x))
    sampler = RationalFKCFTP(
        g, config["x"], max_trials=128, max_updates=config["max_cftp_updates_per_sector"],
        max_connectivity_steps=100_000_000_000, max_random_words=config["max_random_words_per_sector"],
        max_integer_draws=64, initial_horizon=8192, replay_backend="native",
    )
    grid = config["gamma_t"]
    trajectories = []
    for trajectory in range(config["N"]):
        sampler_rngs = [np.random.default_rng(np.random.SeedSequence([config["seed"], trajectory, lane]))
                        for lane in range(3)]
        samples = [sampler.sample(rng) for rng in sampler_rngs[:2]]
        labels = [-1] * len(grid)
        record = {"trajectory": trajectory, "labels": labels,
                  "sampler_status": [sample.status for sample in samples],
                  "proposals": 0, "accepted": 0, "status": "SAMPLER_ABSTENTION"}
        if all(sample.syndrome is not None for sample in samples):
            sections = [fill(sample.syndrome) for sample in samples]
            state = CSSState.from_fillings(g, *sections)
            if any(not np.array_equal(state.syndromes[i], sample.syndrome) for i, sample in enumerate(samples)):
                raise ValueError("initial section does not have the sampled boundary")
            engine = ProposalCTMC(g, state, w, w, config["gamma"], sampler_rngs[2])
            if engine.total_proposal_rate != 12 * config["gamma"] * g.L ** 4:
                raise ValueError("incorrect native rate")
            for col, t in enumerate(grid):
                budget = config["max_proposals_per_trajectory"] - engine.proposals
                advance = engine.advance_to(t / config["gamma"], max_proposals=budget)
                if not advance.complete:
                    record["status"] = advance.reason
                    break
                residuals = [g.homology(engine.state.errors[i] ^ fill(engine.state.syndromes[i]))
                             for i in range(2)]
                labels[col] = ((residuals[0] >> zbit) & 1) | (((residuals[1] >> xbit) & 1) << 1)
            else:
                record["status"] = "COMPLETE"
            if labels[0] != 0:
                raise ValueError("initial one-qubit readout is not the identity")
            record.update(proposals=engine.proposals, accepted=engine.accepted)
        trajectories.append(record)
    rows = []
    for col, t in enumerate(grid):
        labels = [traj["labels"][col] for traj in trajectories]
        row = probability_interval(
            sum(label > 0 for label in labels), labels.count(-1), config["N"],
            confidence=0.99, comparisons=len(grid), initial_tv_bound=0.0,
        )
        rows.append({"gamma_t": t, "counts_I_Z_X_Y": [labels.count(i) for i in range(4)], **row})
    return {
        "status": "BOUNDED_ALTERNATE_ENCODING_HOT_REFERENCE",
        "registration": config,
        "scope": (
            "One encoded qubit using the specified deterministic GF(2) thermal section, "
            "with the other five logical inputs fixed and traced out at readout. The same "
            "section is used by the fixed final decoder. No minimum-fill or optimal recovery result."
        ),
        "rows": rows,
        "trajectories": trajectories,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--dependencies", type=Path)
    parser.add_argument("--code-root", type=Path, help="Writable portable C7 tree for a fresh run")
    args = parser.parse_args()
    c7 = Path(__file__).resolve().parent.parent / "c7"
    if args.code_root:
        c7 = args.code_root.resolve()
    if not (c7 / "native_cftp.py").is_file():
        parser.error("code root does not contain native_cftp.py")
    if args.code_root is None and sys.platform != "win32":
        parser.error("on this platform prepare portable C7 and supply --code-root")
    sys.path[:0] = [str(c7)] + ([str(args.dependencies.resolve())] if args.dependencies else [])
    started = perf_counter()
    record = benchmark()
    record["wall_seconds"] = perf_counter() - started
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(record, stream, indent=2, allow_nan=False)
        stream.write("\n")
    print(record["status"], sum(row["status"] == "COMPLETE" for row in record["trajectories"]))


if __name__ == "__main__":
    main()
