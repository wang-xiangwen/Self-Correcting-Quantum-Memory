# P1 · Formal proofs by numbered result

This package accompanies *A sharp quantum memory threshold and the exact cold-phase lifetime exponent of the four-dimensional toric code*. The [result index](RESULTS.md) links to 66 Lean source files, with current manuscript numbers matched by label and original file identifiers retained.

Each numbered file lists the corresponding Lean declarations and contains its supporting source. Some support is shared across results. The build reproduces the original internal module boundaries in a generated workspace under the ignored `.lake/` directory, preserving import scopes and private declarations. The [claim table](claims.tsv) identifies the theorem names, and the [source map](source-map.tsv) identifies where each supporting module appears in the numbered files.

## Build and replay

Install Python 3.9 or later and [Elan](https://github.com/leanprover/elan). From this directory run:

```sh
python build.py --cache --check-index --verify
```

The script uses the pinned Lean and Mathlib versions and builds `PaperA.ClaimResults`. The verification step checks the types of the recorded declarations, replays the indexed declarations with the Lean kernel, and checks their transitive axioms. Use `python build.py --prepare-only` to materialize the workspace for inspection, or omit `--cache` after the dependency cache is available. After a change to the anchored declarations, `python build.py --fingerprint` regenerates [types.tsv](verification/types.tsv) and [axioms.tsv](verification/axioms.tsv) from the built workspace. The restored Lean workspace is at `.lake/project`.

The repository contains the numbered sources, the pinned dependency files, and the proof index and verifier. See [LICENSE](LICENSE) for reuse.

The [verification record](verification/replay.log) shows the comparison of 704
declaration types and the kernel replay for the 66 indexed results.
The [per-declaration axiom audit](verification/axioms.tsv) maps each declaration
to its paper labels and lists the transitive axioms reported by Lean. The only
axioms found are `propext`, `Classical.choice` and `Quot.sound`.

The [heat-bath example](verification/heat-bath.lean.in) specializes Theorems 3.1
and 3.2 at positive attempt rate, a strictly cold penalty, an admissible error
tolerance and zero added Lamb shift. It constructs the code-space isometry
at every size and proves a positive rate floor independent of the size.
After the build, replay the example from this directory with:

```sh
cd .lake/project
cp ../../verification/heat-bath.lean.in verification/HeatBath.lean
lake env lean verification/HeatBath.lean
```
