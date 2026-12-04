# v1.1.0

This version accompanies the revised manuscript on the quantum memory threshold and cold-phase lifetime of the four-dimensional toric code.

- The 150-page manuscript includes expanded proofs, additional references to the original literature, and ten vector figures with their generation scripts.
- The Lean companion covers all 66 numbered results. It includes the proof index, supporting sources, pinned Lean 4.36.0 and Mathlib, and the recorded kernel and axiom checks for 704 declarations. The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.
- The numerical checks and the six native benchmark protocols remain reproducible from the archived code and data.

Start with `README.md`. Run `python code/replay.py --check-release` within this project directory to check the shipped files.

The software is MIT-licensed. The manuscript, original figures, and numerical records are CC BY 4.0. See `LICENSE.md` for the scope of each license.

Project DOI: https://doi.org/10.5281/zenodo.24667535

Earlier version DOI: https://doi.org/10.5281/zenodo.24667536
