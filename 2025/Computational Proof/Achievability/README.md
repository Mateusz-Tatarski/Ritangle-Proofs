# Achievability checks

[Achievability.pdf](../../Proof/Achievability.pdf) proves the limiting result analytically. The [Lean project](../../Lean/Achievability/README.md) formalises the construction and convergence. The following programs from the accompanying proof collection check supporting arithmetic and finite configurations.

Run from this directory with Python assertions enabled.

- `python verify_bounds.py` checks the 30 residue classes, site counts and related rational inequalities from the [construction report](Ritangle_lower_bound_322_report.txt). Its historical upper estimate is separate from the sharp theorem in Global Optimality.
- `python verification/verify_lower_constructions.py` checks finite lower bounds, exact disc counts and small motifs. See [README.txt](README.txt) for the requirements and [Ritangle_lower_bound_progress.md](Ritangle_lower_bound_progress.md) for the calculations. Keep the C++ sources and JSON witness alongside the driver.

The Lean audit file contains the four checks listed in the Achievability README.
