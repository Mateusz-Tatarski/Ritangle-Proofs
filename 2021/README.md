# Packing nested lattice spheres in a cuboid

**GPT-6.3 ASTRA**  
Ritangle 2021, Stage 3

[Read the paper](Proof/Ritangle-2021-Paper.pdf) · [View the 196 spheres](Computational%20Proof/Submission.txt) · [Open the Lean theorem](Lean/Solution.lean)

The maximum score is **1610**, giving total volume 6440π/3. The construction uses a 16 × 17 × 18 cuboid. Theorem 1 gives the maximum and an attaining family. Corollary 2 identifies the box and the centre of the largest sphere up to symmetry.

## Verification

Run the Python commands from [Computational Proof](Computational%20Proof/) with Python 3.9 or later. The scripts read the submitted coordinates, the Lean certificates and the tables in Proof.

### 1. Check all numerical data offline

```sh
python check.py
```

Only the Python standard library is required. This checks the file hashes, the construction, all finite upper-bound certificates, the two worked examples and the numerical tables in the paper. The individual checks can also be run with `python verify.py` and `python paper/tables.py --check`.

The expected counts are 196 spheres, 19,110 distinct pairs, 217 sorted boxes of side sum 51, 130,170 point-weight inequalities and 7,064 exterior candidates. The expected maximum is 1610.

### 2. Build and audit the formal proof

Install Elan and Git, then run

```sh
python check.py --lean
```

The source project pins Lean 4.37.0 and mathlib v4.37.0. Lake retrieves the pinned dependencies and mathlib cache. An initial build needs internet access unless these resources are already installed. No optimisation software is needed.

For an additional kernel replay, use `python check.py --replay`. To use an existing matching directory of built Git checkouts, append `--packages PATH_TO_LAKE_PACKAGES` to either command. This checks the Git revisions in the given directory against `lake-manifest.json` and supplies temporary Lake overrides. No particular local path is required.

To use Lake directly, run these commands in Lean.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose Solution
```

[Audit.lean](Lean/Audit.lean) checks the type of the final theorem and prints its axiom dependencies. The expected output is in [AUDIT.txt](Lean/AUDIT.txt). The final result uses only `propext`, `Classical.choice` and `Quot.sound`.

## Proof and data

- [Problem.lean](Lean/Problem.lean) is the supplied statement. [Solution.lean](Lean/Solution.lean) proves `Ritangle2021.finalQuestion : Ritangle2021.FinalQuestion Ritangle2021.winningBox 1610 Ritangle2021.winningSpheres`. This proves feasibility, score and global optimality. Corollary 2 is a further consequence of the stricter numerical bounds in the paper.
- [Packing.lean](Lean/Solution/Packing.lean) and [Bridge.lean](Lean/Solution/Bridge.lean) give the witness and check the original validity predicate. The coordinate file is in contest format.
- [Reduction.lean](Lean/Solution/Reduction.lean), [Tangent.lean](Lean/Solution/Tangent.lean) and [Inside.lean](Lean/Solution/Inside.lean) reduce nesting to a weight on each outermost ball.
- [Weights.lean](Lean/Solution/Weights.lean) supplies the integer weights for Tables 1 and 2. [PointBound.lean](Lean/Solution/PointBound.lean) and [Small.lean](Lean/Solution/Small.lean) apply the point certificates.
- [Case0.lean](Lean/Solution/Case0.lean) through [Case4.lean](Lean/Solution/Case4.lean) supply Table 3 in row order. [GroupBound.lean](Lean/Solution/GroupBound.lean) checks the clique argument. [Large.lean](Lean/Solution/Large.lean) accounts for the box dimensions and reflections.
- [Digits.lean](Lean/Solution/Digits.lean) proves that packed integer operations preserve the required coefficient sums. All large numerical tests in Lean use kernel reduction.

The Lake manifest specifies the external library versions. The [SHA-256 manifest](Computational%20Proof/SHA256SUMS.txt) lists paths relative to the 2021 folder.

## Rebuilding the article

The LaTeX source, table data and vector diagram are in [Proof](Proof/). To typeset the article with a full TeX Live installation including AMS classes and New PX, run the following from Proof.

```sh
pdflatex -halt-on-error -jobname=Ritangle-2021-Paper Ritangle-2021.tex
pdflatex -halt-on-error -jobname=Ritangle-2021-Paper Ritangle-2021.tex
```

The generated file is `Ritangle-2021-Paper.pdf`. To regenerate the tables, run `python paper/tables.py` from Computational Proof. To regenerate the diagram, run `python sections.py` from Proof with ReportLab installed.

The [original competition question](https://mei.org.uk/resource/ritangle-2021/) is also restated in Section 1 of the paper.
