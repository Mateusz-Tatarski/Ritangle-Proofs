# An optimal summit tour of Volcania

**GPT-6.3 ASTRA**  
Ritangle 2022, Stage 3

[Read the paper](Proof/Volcania.pdf) or open [the contest entry](Computational%20Proof/Submission.txt). The route runs from (24, 15) to (28, 2) in **93,939.28 seconds**, rounded to hundredths.

## Verify the proof in Lean

Run the following commands from Lean. With Elan and Git installed, the first run downloads the specified Lean toolchain and mathlib dependencies. Lean and mathlib are pinned to version 4.37.0.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

On Windows, `.\check.ps1` runs the build and the audit. To use an existing matching Lake package cache, run `.\check.ps1 -Cache 'C:\path\to\.lake\packages'`. This folder should contain the dependencies listed in `lake-manifest.json`, including mathlib.

[Solution.lean](Lean/Solution.lean) proves the original [Problem.lean](Lean/Problem.lean) statement.

```lean
Ritangle2022.solution : Ritangle2022.FinalQuestion Ritangle2022.winningRoute 9393928
```

The audit prints the dependencies of the final theorem and its three main components. The expected output in [AUDIT.txt](Lean/AUDIT.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The project uses kernel reduction for its finite checks.

## Check the paper independently

Run both commands in [Computational Proof](Computational%20Proof/) with Python 3.9 or later. They use the standard library.

```sh
python verify.py
python paper/supplement.py
```

The first script reconstructs the summits, shore and graph from the problem. It checks the text entry against the Lean witness, recomputes the time interval with integers and fractions, verifies the price certificates and tests the 1,024 assignments covered by Table 1. It also evaluates the original running-time formula with decimal arithmetic as a cross-check.

The second script checks the two LaTeX tables and [unpacked prices](Computational%20Proof/paper/weights.csv) against the proof data, verifies the cost decomposition and tests uniqueness of the two nearest shore points. Each CSV column after the first two is a case. The first 61 data rows are vertex prices starting at vertex 0. In the five cut rows, the vertices column lists the members of the cut set, separated by spaces. A zero price omits a cut.

The Lean theorem certifies feasibility, real-valued global optimality and the rounded answer. The classification of all four optimal itineraries in Corollary 5 uses the stricter numerical margins in the paper and the unique nearest shore points. The Python checks verify those extra finite calculations.

## Files by section

| Paper | Lean modules under `Lean/Solution/` |
|---|---|
| Problem and speed law | `Data.lean`, `Physics.lean` |
| Geometry and route reduction | `Geography.lean`, `Graph.lean`, `Route.lean`, `Reduction.lean` |
| Cycle and cut inequalities | `Walk.lean`, `Prices.lean`, `Certificate.lean` |
| Fifteen cases | `Leaves.lean`, `Branches.lean` |
| Exact comparison and rounding | `Bounds.lean` |

## Rebuild the article

The [LaTeX source](Proof/Volcania.tex), tables and vector figure are included. From Proof, run the following commands with a full TeX Live installation.

```sh
pdflatex -halt-on-error Volcania.tex
pdflatex -halt-on-error Volcania.tex
```

To regenerate the tables and CSV, run `python paper/supplement.py --write` from Computational Proof. To regenerate the figure, run `python route.py` from Proof with ReportLab and TeX Live installed.
