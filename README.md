# A sharp quantum memory threshold and the exact cold-phase lifetime exponent of the four-dimensional toric code

**Xiangwen Wang** · Technical University of Munich · Manuscript dated 28 November 2026

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Numerical replay](code/replay.py) · [Lean proofs](lean/PaperA) · [Zenodo archive (v1.0.0)](https://doi.org/10.5281/zenodo.24667536)

For six logical qubits in the prescribed Gibbs encoding, the memory threshold coincides with the thermodynamic transition for complete single-face KMS rates with a size-independent positive floor and finite cap. At fixed finite homogeneous cold penalty and fixed admissible error tolerance, the log lifetime divided by the linear size tends to $2/\xi$ for both the prescribed and optimal final readouts. Here $\xi$ is the axial correlation length of the dual Ising model. [Theorems III.1 and III.2](paper/sections/sec00_main_results.tex)

## Reproduce the numerical checks

Run these commands from the repository root with Python 3.12. The quick check uses the standard library.

```sh
python code/replay.py
```

The quick check recomputes finite Ising-tube transfer data at five activities (30 exact regression checks) and verifies the label counts and intervals for 24 stored one-qubit trajectories. It then evaluates the analytic lower and upper bounds on $2/\xi$ at $w=\ln 8$, giving 1.822326904001 and 2.385431784308, respectively. [Appendix J](paper/appendices/appT_static_rate_protection.tex) · [Tube calculation](code/benchmarks/static_tube.py) · [One-qubit example](code/benchmarks/hot_reference.py) · [Formula checks](code/benchmarks/paper_checks.py)

For the full native replay, install the pinned dependencies in a Python 3.12 virtual environment.

```sh
python -m pip install -r code/requirements-replay.txt
python code/replay.py --native
```

The six protocols use legal Gibbs syndromes, equal activities $x=e^{-w}$ in both sectors, and the original six-qubit R1-B decoder. The replay checks the five local flip rates in Eq. (9) and the total proposal rate $12\gamma L^4$. It verifies the stored decoder certificates and reconstructs the counts from the label arrays. Each trajectory has nine registered readout times through $\gamma t=1$. [Storage dynamics](code/model/dynamics.py) · [Decoder](code/model/frame.py) · [Online decoder](code/model/online_prefix_frame.py) · [Initial sampler](code/model/exact_sampling.py)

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

In `paper/`, run `tectonic main.tex` (tested with Tectonic 0.17.0) or use `latexmk -pdf main.tex` with REVTeX 4.2 and BibTeX. The main file loads the sections and appendices in reading order. Figures 1 and 4 are drawn directly in TeX. The PDFs for Figures 2 and 3 are included beside their plotting scripts. To redraw them with Matplotlib (tested with 3.11.2), run from the repository root.

```sh
mkdir figure-output
python paper/figures/make_A_hot_side_mechanism.py figure-output/hot_side_mechanism.pdf
python paper/figures/make_A_winding_pair.py figure-output
```

## Lean coverage

The Lean 4.36.0 project proves two named lemmas in Appendix A. Lemma A.1 covers FK sampling with the zero-winding constraint. Lemma A.2 covers the safety of a single-face update in the primal and dual sectors and its connection to the prescribed correction. [Appendix A](paper/appendices/appA_geometry.tex) · [FK homology](lean/PaperA/FKHomology.lean) · [Projection safety](lean/PaperA/ProjectionSafety.lean) · [Dual sector](lean/PaperA/DualSafety.lean) · [Decoder agreement](lean/PaperA/DecoderAgreement.lean)

The Lean declarations for the threshold and exact exponent are propositions awaiting proof. The target for Theorem VI.5 concerns approach to an entanglement-breaking channel. The two full Gibbs replacement targets belong to the companion P4 and are grouped under `CompanionP4`. [Target statements](lean/PaperA/Targets.lean)

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker PaperA.FKHomology
lake env leanchecker PaperA.ProjectionSafety
lake env leanchecker PaperA.DualSafety
lake env leanchecker PaperA.DecoderAgreement
```

From the repository root, `python code/replay.py --check-release` checks the distributed files against [RELEASE.sha256](RELEASE.sha256). It checks the bytes of PDFs, the ZIP archive and the historical source and reference files as distributed. Other text files use LF line endings for fingerprinting.

## Citation and reuse

For the theoretical results, cite Xiangwen Wang, *A sharp quantum memory threshold and the exact cold-phase lifetime exponent of the four-dimensional toric code*, manuscript dated 28 November 2026. The manuscript, code, numerical records and Lean sources were archived together on 30 November 2026 as v1.0.0. To identify the exact materials used, cite the version DOI. [10.5281/zenodo.24667536](https://doi.org/10.5281/zenodo.24667536) · [Citation metadata](CITATION.cff)

For a reference to this project across all versions, use [10.5281/zenodo.24667535](https://doi.org/10.5281/zenodo.24667535).

The manuscript, original figures, and numerical records are available under CC BY 4.0. The author's Python, C, and Lean sources, including the figure scripts, are available under MIT. The same division applies inside the native replay archive. [License terms and scope](LICENSE.md)
