# Ritangle 2025 — Achievability and Global Optimality

Both papers and their TeX sources are in [Proof](Proof/). Each has a separate Lean project and a computational supplement.

| Paper | Formal proof | Computational checks |
| --- | --- | --- |
| [Achievability](Proof/Achievability.pdf) | [Build instructions](Lean/Achievability/README.md) | [Construction and finite bounds](Computational%20Proof/Achievability/README.md) |
| [Global Optimality, 64 pages](Proof/Global-Optimality.pdf) | [Build instructions](Lean/Global-Optimality/README.md) · [Proof map](Lean/Global-Optimality/PROOF_MAP.md) · [Verification record](Lean/Global-Optimality/VERIFICATION.md) | [Paper supplement](Computational%20Proof/Global-Optimality/README.md) · [Recorded receipt](Computational%20Proof/Global-Optimality/evidence/receipt.json) |

## Lean

Each Lean folder is self-contained at the source level and pins Lean 4.37.0 and mathlib v4.37.0. The Global Optimality project includes its own copy of the Achievability modules so the two projects build independently. Install Elan, then run the following commands inside each project directory under Lean. The first build requires access to the pinned dependencies unless they are already cached.

```powershell
$env:LEAN_NUM_THREADS = '1'
lake exe cache get
lake build
lake env lean tools/Audit.lean
```

On Linux or macOS, use `export LEAN_NUM_THREADS=1` for the first line. The Global Optimality build can take hours. The proof map explains where Lean uses different derivations and finite calculations from the paper.

## Computational verification

Run the Python commands with assertions enabled. The complete set of checks requires Python 3.10 or later, NumPy and a C++20 compiler with 128-bit integer support such as GCC. Each command below starts from the directory named above it.

### Computational Proof/Achievability

The main limiting argument is analytic. These programs check supporting constructions, exact arithmetic and finite examples.

```sh
python verify_bounds.py
python verification/verify_lower_constructions.py
```

### Computational Proof/Global-Optimality

Keep the seven input ZIPs in `01_Proof_Chain` intact. The driver opens them at their supplied paths. The full paper replay uses both commands below. Reduce the job count if needed.

```sh
python verify_global.py --jobs 12 --check-ub
python exact_chords.py
```

For a quick setup test use `python verify_global.py --preflight-only`. To check the recorded final comparison table use `python evidence/crosscheck.py`. The recorded data, logs and receipt are in [evidence](Computational%20Proof/Global-Optimality/evidence/).

## Rebuilding the papers

From Proof, run the first command twice and the second three times with TeX Live.

    pdflatex -halt-on-error Achievability.tex
    pdflatex -halt-on-error Global-Optimality.tex

The Global Optimality sections and vector plot are in [paper](Proof/paper/). To regenerate the plot from the recorded comparisons, run `python margin_plot.py` in Proof with ReportLab installed.

## Integrity

[SHA256SUMS.txt](SHA256SUMS.txt) covers the current files except itself. The [original list](Original-SHA256SUMS.txt) uses the incoming paths. The [inventory](Remaining%20files.md) records the differences found before reorganisation.

The [source manifest](Computational%20Proof/Global-Optimality/SOURCE_MANIFEST.csv) covers the seven archives with updated PDF metadata. The earlier receipt records the archives used for the original run.
