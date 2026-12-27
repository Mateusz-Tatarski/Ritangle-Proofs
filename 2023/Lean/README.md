# Ritangle 2023 in Lean

The [entry point](Ritangle2023.lean) proves the following statement in the
`Ritangle2023` namespace.

```lean
theorem finalQuestion : FinalQuestion 2027 16 9 7 eleven twelve
```

The four integers are hundredths of the example, combined, eleven-team
and twelve-team scores, respectively. Optimisation precedes rounding.
The two exact minima are $1/11$ and $4/55$.

| Module | Purpose |
| --- | --- |
| [Problem](Ritangle2023/Problem.lean) | Supplied formal statement |
| [Bounds](Ritangle2023/Bounds.lean) | Universal lower bounds, independent of the data |
| [Witnesses](Ritangle2023/Witnesses.lean) | Explicit data for all three schedules |
| [Verify](Ritangle2023/Verify.lean) | Kernel checks of the example, validity and exact scores |
| [Ritangle2023](Ritangle2023.lean) | Optimality, exact sum and all rounded results |
| [Audit](Audit.lean) | The final statement and its axiom dependencies |

The kernel checks use `decide +kernel`. The final theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. The [text checker](../Computational%20Proof/tools/check.py) compares every
pairing in the entry with the data used in Lean.

## Build

This project uses Lean 4.37.0 and Mathlib v4.37.0. On Windows, pass `-Cache`
to `.\check.ps1` to use an existing matching Lake packages directory.

For a standalone copy with Lake and Elan installed, run these commands from
this folder.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```
