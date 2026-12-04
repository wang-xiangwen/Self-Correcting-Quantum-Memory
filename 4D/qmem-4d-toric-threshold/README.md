# A sharp quantum memory threshold and the exact cold-phase lifetime exponent of the four-dimensional toric code

**Xiangwen Wang** · Technical University of Munich · Version v1.1.0

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Numerical replay](code/replay.py) · [66 Lean results](lean/RESULTS.md) · [Release notes](RELEASE_NOTES.md) · [Earlier archive (v1.0.0)](https://doi.org/10.5281/zenodo.24667536)

For six logical qubits in the prescribed Gibbs encoding, the memory threshold coincides with the thermodynamic transition for complete single-face KMS rates with a size-independent positive floor and finite cap. At fixed finite homogeneous cold penalty and fixed admissible error tolerance, the log lifetime divided by the linear size tends to $2/\xi$ for both the prescribed and optimal final readouts. Here $\xi$ is the axial correlation length of the dual Ising model. [Theorem 3.1](paper/main.tex#L743) · [Theorem 3.2](paper/main.tex#L808)

## Reproduce the numerical checks

Run these commands from the project directory with Python 3.12. The quick check uses the standard library.

```sh
python code/replay.py
```

The quick check recomputes finite Ising-tube transfer data at five activities (30 exact regression checks) and verifies the label counts and intervals for 24 stored one-qubit trajectories. It then evaluates the analytic lower and upper bounds on $2/\xi$ at $w=\ln 8$, giving 1.822326904001 and 2.385431784308, respectively. [Section 16](paper/main.tex#L6424) · [Tube calculation](code/benchmarks/static_tube.py) · [One-qubit example](code/benchmarks/hot_reference.py) · [Formula checks](code/benchmarks/paper_checks.py)

For the full native replay, install the pinned dependencies in a Python 3.12 virtual environment.

```sh
python -m pip install -r code/requirements-replay.txt
python code/replay.py --native
```

The six protocols use legal Gibbs syndromes, equal activities $x=e^{-w}$ in both sectors, and the original six-qubit R1-B decoder. The replay checks the five local flip rates and the total proposal rate $12\gamma L^4$. It verifies the stored decoder certificates and reconstructs the counts from the label arrays. Each trajectory has nine registered readout times through $\gamma t=1$. [Storage dynamics](code/model/dynamics.py) · [Decoder](code/model/frame.py) · [Online decoder](code/model/online_prefix_frame.py) · [Initial sampler](code/model/exact_sampling.py)

| Linear size | Activity | Registered trajectories | Certified labels / registered slots |
| --- | --- | ---: | ---: |
| 5 | 1/8 | 8 | 72 / 72 |
| 5 | 13/100 | 8 | 72 / 72 |
| 5 | 4/25 | 4 | 9 / 36 |
| 5 | 1/4 | 2 | 0 / 18 |
| 6 | 1/8 | 8 | 72 / 72 |
| 6 | 13/100 | 8 | 60 / 72 |

Unresolved slots stay in the denominator. At $L=5$, $x=1/4$, both R1-B trajectories have unresolved initial readouts. The separate 24-trajectory example uses a feasible GF(2) filling for its one-qubit encoder and decoder. The numerical records cover finite heat-bath runs with a floating-point event clock. The threshold, the infinite-volume exponent and the bounds uniform over quantum encodings have analytic proofs in the paper.

To inspect the six protocols, raw observations and complete historical reader, export them to a new directory. The export reconstructs `A/protocols/`, `A/results/` and `c7/`. The protocols retain their original version identifiers and match the launch receipts. [Native replay archive](code/benchmarks/native-replay.zip)

```sh
python code/replay.py --unpack replay-work
```

## Build the paper and figures

In `paper/`, run `tectonic main.tex` with Tectonic 0.17.0. The single TeX source contains the text and appendices, and the bibliography style is included. The ten vector figures and their Matplotlib scripts use shared typography, colors, and PDF export settings in `paper/figures/figure_style.py`. For example, run from the project directory.

```sh
mkdir figure-output
python paper/figures/make_A_hot_side_mechanism.py figure-output/hot_side_mechanism.pdf
python paper/figures/make_A_winding_pair.py figure-output
```

## Build and replay the Lean proofs

The Lean 4.36.0 package contains 66 numbered source files for the results in the proof index, including the threshold and the exact cold-phase lifetime exponent. From `lean/`, use Python 3.9 or later and Elan. The build restores shared supporting modules in the local `.lake/` directory. [Result index](lean/RESULTS.md) · [Build instructions](lean/README.md)

```sh
cd lean
python build.py --cache --check-index --verify
```

The recorded run checked the types of 704 declarations and replayed the proofs corresponding to the 66 indexed results. The fixed-clock heat-bath example instantiates the main threshold and exponent theorems. [Kernel replay](lean/verification/replay.log) · [Per-declaration axioms](lean/verification/axioms.tsv) · [Heat-bath example](lean/verification/heat-bath.lean.in)

From the project directory, `python code/replay.py --check-release` checks the distributed files against [RELEASE.sha256](RELEASE.sha256). It checks the bytes of PDFs, the ZIP archive and the historical source and reference files as distributed. Other text files use LF line endings for fingerprinting.

## Citation and reuse

For the theoretical results, cite Xiangwen Wang, *A sharp quantum memory threshold and the exact cold-phase lifetime exponent of the four-dimensional toric code*. Cite the repository snapshot and its commit when referring to the numbered Lean proofs. The earlier v1.0.0 manuscript, code, numerical records, and partial formalization were archived together on 30 November 2026. [Earlier version DOI](https://doi.org/10.5281/zenodo.24667536) · [Citation metadata](CITATION.cff)

For a reference to this project across all versions, use [10.5281/zenodo.24667535](https://doi.org/10.5281/zenodo.24667535).

The manuscript, original figures, and numerical records are available under CC BY 4.0. The author's Python, C, and Lean sources, including the figure scripts, are available under MIT. The same division applies inside the native replay archive. [License terms and scope](LICENSE.md)
