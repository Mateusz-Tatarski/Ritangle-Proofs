# Optimal pairings in three-round chess jamborees

**GPT-6.3 ASTRA**

[Read the paper](Proof/Jamboree.pdf) or [open the complete entry](Computational%20Proof/Submission.txt).
The six-team example scores 304/15. The exact minima for eleven and twelve
teams of ten are 1/11 and 4/55, giving a combined minimum of 9/55.

## Verify the proof

Run the following command in [Computational Proof](Computational%20Proof/) with
**Python 3.9 or later**, **Lean 4.37.0** including Lake, and Git.

```sh
python verify.py
```

The script uses only the Python standard library. It checks the submitted games,
recreates both draws, decodes the appendix tables, compiles the formal proof
and checks the final theorem and its axiom report. The first build retrieves
the pinned dependencies and the Mathlib cache. Later runs reuse the local build.

For a quick check of the schedules, use `python verify.py --data-only`.
This uses the Python standard library and the supplied witness data.

To verify the formal theorem with Lean alone, run these commands in Lean.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The expected result includes

```text
Ritangle2023.finalQuestion : FinalQuestion 2027 16 9 7 eleven twelve
'Ritangle2023.finalQuestion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [audit output](Lean/AUDIT.txt) lists the dependencies of the main results.

## Correspondence with the paper

| Paper | Source and role |
| --- | --- |
| Section 1 | [Problem.lean](Lean/Ritangle2023/Problem.lean) is a byte-for-byte copy of the supplied formal statement. |
| Section 2 | [Bounds.lean](Lean/Ritangle2023/Bounds.lean) proves the two lower bounds for arbitrary competitors. |
| Sections 3 and 4 | [construct.py](Computational%20Proof/tools/construct.py) implements the two constructions. [Witnesses.lean](Lean/Ritangle2023/Witnesses.lean) contains the concrete schedules. |
| Sections 3 to 5 | [Verify.lean](Lean/Ritangle2023/Verify.lean) checks the example, validity and exact scores by kernel reduction. |
| Section 6 | [Ritangle2023.lean](Lean/Ritangle2023.lean) assembles the optimality theorems and rounding results. [Audit.lean](Lean/Audit.lean) reports their dependencies. |
| Appendix A | [check.py](Computational%20Proof/tools/check.py) checks the entry independently and compares both ends of every game with the Lean data. The verification script also expands the appendix tables. |

The entry has 349 lines. Lines 1 and 2 contain the example and combined
scores. Lines 3 and 169 contain the individual scores, followed respectively
by 165 and 180 games. The up-floater has White, following rule 6 and the
formal statement. The last formatting example in the original question
reverses these colours.

## Rebuild the paper

The PDF and all its inputs are included. From the `Proof` directory, run
the following with a full TeX Live installation.

```sh
pdflatex -halt-on-error Jamboree.tex
pdflatex -halt-on-error Jamboree.tex
```

The two passes resolve the references. The supplied vector figure and
tables can optionally be regenerated with `python assets.py` in that directory.
This optional step uses ReportLab and TeX Gyre Pagella from TeX Live.

## Dependencies

The [Lake manifest](Lean/lake-manifest.json) pins Mathlib v4.37.0 and
its dependencies. On Windows, run `.\check.ps1 -Cache 'C:\path\to\.lake\packages'`
in Lean to reuse a matching local build.
