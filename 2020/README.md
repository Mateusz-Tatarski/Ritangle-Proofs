# Ritangle 2020

The square and the 2 × 1 rectangle each have four equal-area regions. Their minimum internal cut lengths round to **1.9756** and **2.9132**, respectively.

| Proof | Source | Numerical verification |
| --- | --- | --- |
| [Least-perimeter partitions into four equal areas](Proof/Four-equal-areas.pdf), 15 pages | [Article](Proof/Four-equal-areas.tex) | [verify.py](Proof/verify.py) |
| [Four equal areas with the shortest cuts](Proof/Ritangle-2020.pdf), 11 pages | [Stage 3 paper](Proof/Ritangle-2020.tex) | [check.py](Proof/check.py) |

The papers derive the numerical bounds by rational arithmetic. The optional checks use Python 3.9 or later with assertions enabled. Run both from the Proof folder.

```sh
python verify.py
python check.py
```

## Lean

The [Lean project](Lean/README.md) follows the 15-page article. [Ritangle2020.lean](Lean/Ritangle2020.lean) proves both minima and `finalQuestion`. The [audit output](Lean/AUDIT.txt) records the dependencies of the main results.

In the `Lean` directory, use Elan and the supplied Lean 4.37.0 toolchain and Lake manifest.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

On Windows, run `.\check.ps1` from Lean. Pass `-Cache` with the path to a matching Lake packages directory to reuse a local build.

## Rebuilding the PDFs

Use TeX Live with New PX and Source Sans Pro. From Proof, run each TeX command twice to resolve references.

```sh
pdflatex -halt-on-error Four-equal-areas.tex
pdflatex -halt-on-error Ritangle-2020.tex
```

The Stage 3 diagrams are in [figures](Proof/figures/). The article uses the [vector drawings and TeX labels](Proof/figures/article/). To regenerate them, run `python drawings.py` and `python figures.py` in Proof with ReportLab and TeX Live installed. The Stage 3 drawings embed TeX Gyre Heros and Termes for the labels.
