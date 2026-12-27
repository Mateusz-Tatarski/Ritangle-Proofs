# Ritangle 2020, Stage 3

The proof treats the formulation with four connected open components and a closed cut set of finite length. All lengths are internal lengths, counted once.

- `Ritangle-2020.tex` is the complete proof. Its first page gives the constructions.
- `figures/` contains the vector illustrations used by the source.
- `figures.py` regenerates those illustrations with Python, ReportLab and the TeX Gyre fonts from TeX Live. This step is optional.
- `Four-equal-areas.tex` is the longer article. It uses the diagrams and TeX labels in `figures/article/`. Run `python drawings.py` to regenerate them.
- `check.py` verifies the numerical comparisons by rational bounds. It requires Python 3.9 or later and uses only the standard library. Run it with assertions enabled.

Use a TeX Live installation with the New PX and Source Sans Pro fonts. From the directory containing this file, run

```sh
python check.py
pdflatex -halt-on-error Ritangle-2020.tex
pdflatex -halt-on-error Ritangle-2020.tex
```

The second TeX pass sets the PDF bookmarks. The proof is mathematical. The Python script certifies its numerical inequalities, and no numerical search is required.
