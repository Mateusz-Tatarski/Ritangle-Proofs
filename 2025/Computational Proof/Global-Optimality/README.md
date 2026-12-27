# The optimal score for periodic three-radius disc coverings of the square lattice

This supplement accompanies the paper. The theorem concerns the score of a periodic covering with at most three positive radii and arbitrary real periods. The executable calculations verify the finite estimates used by the geometric proof.

## Reproduce the calculations

Run both commands here with assertions enabled.

```
python verify_global.py --jobs 12 --check-ub
python exact_chords.py
```

Use Python 3.10 or later, NumPy and a C++20 compiler with signed and unsigned 128-bit integer support. The recorded run used Python 3.12.9, NumPy 2.1.3 and GCC 15.2.0. The compiler defaults to g++ and can be selected with CXX. The job count can be reduced. Neither command needs a network connection. On Windows a short extraction path helps with nested archive paths.

The first command should print FULL_PASS. It writes regenerated files, logs and a JSON receipt to a new subdirectory of Verification_Runs. It includes the separate rational evaluation of the final comparisons. The second command should report that all interval comparisons and floors are unambiguous. It repeats the geometric part of the four-chord computation with exact outward bounds. Appendix A maps the calculation identifiers to the paper.

The verification uses seven archival input packages from 01_Proof_Chain together with the current files in 05_Mathematical_Optimisation. Earlier documents inside the archival inputs describe intermediate results. Use the paper for the proof and the top-level commands for the full calculation. The historical optional tail through 09 and 10 is outside this supplement. The argument uses the six-site lemma and makes no appeal to a separate finite-radius certificate.

## Changes used in the paper

* The common face checker withholds an unpairable-site credit whenever the last interval [0.49,0.50] remains inconclusive. At that step both tested upper endpoints equal 0.50. Only one of the 789 rows required additional subdivisions.
* For the cutoff at 900 the driver updates the extracted Fourier comparison to check 1.000022 as an upper bound for the square-root factor. The driver works on extracted copies.
* Section 8 uses the individual squared distances for the three deletions from the first footprint. Section 12 includes an integer interval verification of the chord comparisons.
* The driver also runs crosscheck.py on the generated final table. The included exact_chords.py is run separately.

## Inspect the recorded evidence

The recorded receipt identifies the original archives. The current archives have updated PDF author metadata and a private library link was removed from the reference paper. SOURCE_MANIFEST.csv records the current archive sizes and checksums. The replay uses the same computational inputs.

The evidence directory contains the receipt, per-stage logs, all four face tables and comparisons.csv. The latter contains 16,878 interval comparisons. Each record gives the left endpoint L of a band of length five in R, the large-disc count coefficient gamma, the type of bound, the two endpoints in q, the site cap, the rate and the exact positive slack. The sweep in finish.py confirms that the union covers all 29 bands with no gaps. The independent arithmetic script uses its original local equation number (8) for equation (13.8) of the paper.

For a quick check of just the last table, run this command from this directory.

```
python evidence/crosscheck.py
```

This assumes the geometric estimates, caps and rates. SHA256SUMS.txt covers the files in this directory except itself. Original-SHA256SUMS.txt records the incoming supplement.

## Typeset the paper

The [paper](../../Proof/Global-Optimality.pdf), [LaTeX source](../../Proof/Global-Optimality.tex) and [vector plot](../../Proof/paper/margins.pdf) are in Proof. Run the following command three times from Proof to resolve references.

    pdflatex -halt-on-error Global-Optimality.tex

Run `python margin_plot.py` from Proof with ReportLab installed to regenerate the plot from the recorded comparison table.
