# Achievability

Lean 4 formalization of the main theorem in [Achievability](../../Proof/Achievability.pdf):
the score of an admissible three-radius periodic covering can be made arbitrarily
close to

\[
L = \frac{30}{1-\pi/(2\sqrt{3})}.
\]

The proof is analytic. It does not rely on enumerating candidate configurations.

## Build

The project pins Lean 4.37.0 and mathlib v4.37.0. From this directory:

```powershell
lake build
```

## Main results

Import `Achievability`. All declarations are in the `Achievability` namespace.

- `construction`: the actual periodic covering for each natural index, with positive
  radii, at most three distinct radii, pairwise separation, and coverage of the whole
  integer grid.
- `familyCountingEstimates`: the paper's key inequality
  π(R − 1)² + T ≤ A − 30N ≤ π(R + 7)².
- `achievability_rate`: an eventual error bound C/(m + 1), with C > 0.
- `achievability_limit`: the scores converge to L.
- `exists_periodic_cover_above`: for every real p < L there is an admissible
  periodic covering with score greater than p.

The paper's positive index corresponds to Lean's index `m + 1`.

## Organization

| Module | Contents |
| --- | --- |
| `Geometry.lean` | Microscopic packing, thirty-site block, partition and distances. |
| `Construction.lean` | Large discs, retained microscopic discs, positive repairs, disjointness and periodicity. |
| `Areas.lean` | Lebesgue measure of half-open unit squares and the area sandwich. |
| `Family.lean` | Integral periods, finite representative boxes and score. |
| `Counting.lean` | Deleted block classes, lifts, area comparison and exact orbit counts. |
| `Asymptotics.lean` | Quantitative estimates and the limit. |
| `Result.lean` | Admissible covering structure and final theorems. |

The formal proof chooses the common repair radius 1/(4R + 4) explicitly. For
the area comparison it selects distinct lifts of deleted grid-site classes in
the plane, avoiding a separate measure construction on the quotient torus.
These choices implement the same counting argument as the paper.

The optional strict-from-below corollary using a reduced large-disc radius
R − 8 is not included. The main achievability theorem, including its O(1/m)
rate, is formalized.

## Verification

For an independent axiom audit, create a Lean file containing

```lean
import Achievability

#print axioms Achievability.familyCountingEstimates
#print axioms Achievability.achievability_rate
#print axioms Achievability.achievability_limit
#print axioms Achievability.exists_periodic_cover_above
```

and run `lake env lean <file>`.
