# The optimal score for periodic three-radius disc coverings

This project proves Theorem 1.1 of *The optimal score for periodic three-radius disc coverings of the square lattice* in Lean 4.

For every admissible covering, the score is strictly below

$$
L_* = \frac{30}{1-\pi/(2\sqrt{3})} = 322.233056580283\ldots
$$

Every smaller real number is exceeded by an admissible covering. The score has supremum $L_*$ and no maximiser. The number of discs per unit area has infimum $(1-\pi/(2\sqrt{3}))/30$ and no minimiser.

[Main.lean](GlobalOptimality/Main.lean) proves **`global_optimality : GlobalClaim`** with no arguments. [OptimalDensity.lean](GlobalOptimality/OptimalDensity.lean) gives the equivalent statements for the original family of closed discs. The [proof map](PROOF_MAP.md) relates the arguments and finite calculations to the 64-page paper, including the places where the derivations differ.

## Build and verify

Use the Lean version in [lean-toolchain](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). This project uses Lean 4.37.0 and mathlib v4.37.0. In a fresh copy with Elan installed, run the following commands from the directory containing `lakefile.toml`.

```powershell
$env:LEAN_NUM_THREADS = '1'
lake exe cache get
lake build
lake env lean tools/Audit.lean
```

On a Unix-like system, use `export LEAN_NUM_THREADS=1` in place of the PowerShell assignment. The single thread keeps memory use down during the large certificate checks. Fetching the mathlib cache is optional if the dependencies are already available. The first project build checks more than a thousand Lean modules and can take hours. The [verification notes](VERIFICATION.md) describe the checks and their scope.

[Audit.lean](tools/Audit.lean) checks the types of the main conclusions, prints their axiom dependencies and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound` in the imported project declarations. The source files contain the finite witnesses. No numerical search program, external solver, Python calculation or paper supplement is required for the proofs.

## Use the results

```lean
import GlobalOptimality

open GlobalOptimality

example : GlobalClaim := global_optimality

example (F : AdmissibleFamily) :
    F.score < 30 / (1 - Real.pi / (2 * Real.sqrt 3)) :=
  family_optimality.1 F

example (p : ℝ) (hp : p < bound) :
    ∃ F : AdmissibleFamily, p < F.score :=
  family_optimality.2.1 p hp

example : sInf (Set.range AdmissibleFamily.density) =
    (1 - Real.pi / (2 * Real.sqrt 3)) / 30 :=
  family_density_optimality.2.2.2.1
```

| Result | Declaration |
| --- | --- |
| Strict upper bound and approximation for every smaller score, least upper bound, supremum and nonattainment | [`theorem_1_1`](GlobalOptimality/Main.lean) |
| A strictly better covering exists for each covering | [`Arrangement.exists_better`](GlobalOptimality/Main.lean) |
| Direct formula for the supremum | [`Pstar_eq`](GlobalOptimality/Main.lean) |
| Verified decimal interval of width $10^{-12}$ | [`bound_decimal`](GlobalOptimality/OptimalDensity.lean) |
| Score and density statements for sets of discs | [`family_optimality`, `family_density_optimality`](GlobalOptimality/OptimalDensity.lean) |
| Covering sequence with a two-sided error of order $1/m$ | [`proposition_2_1`](GlobalOptimality/ConstructionRate.lean) |
| Density in expanding Euclidean squares and independence of the chosen periods | [`AdmissibleFamily.density_limit`, `AdmissibleFamily.score_eq_of_discs_eq`](GlobalOptimality/SquareDensity.lean) |

## What counts as a covering

[DiscFamilies.lean](GlobalOptimality/DiscFamilies.lean) defines `AdmissibleFamily` as a set of centre–radius pairs in the Euclidean plane, represented by $\mathbb C$. It requires the following properties.

- The radii are positive, with at most three distinct values.
- The closed discs cover every point of $\mathbb Z^2$. Their interiors are pairwise disjoint, so tangencies are allowed.
- The family is invariant under integer combinations of two real period vectors with nonzero determinant. There are finitely many translation orbits.

The number of orbits is the cardinality of the image in the translation quotient. For orbit count $d$ and absolute determinant $A$, the density is $d/A$ and the score is $A/d$. [PeriodCell.lean](GlobalOptimality/PeriodCell.lean) identifies the absolute determinant with the area of the half-open fundamental cell.

The geometric proof uses [`Arrangement`](GlobalOptimality/Basic.lean), with one index per orbit. Lean proves that passing from a family to this representation and expanding the orbits recovers the same set of discs (`AdmissibleFamily.discs_recovered`). It also proves equality of the two sets of attainable scores (`family_scores`) and densities (`family_densities`).
