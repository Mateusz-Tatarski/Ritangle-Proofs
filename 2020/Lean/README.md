# Ritangle 2020 in Lean

This is a complete formalisation of *Least-perimeter partitions into four equal areas in a square and a 2 × 1 rectangle*. The project uses Lean 4.37.0 and Mathlib v4.37.0. All declarations are in the namespace `Ritangle2020`.

## Results

`Ritangle2020/Problem.lean` uses Lean's module system and preserves the supplied problem declarations. Both constructions satisfy its exact `Dissection` definition. The following theorems give the stated lengths, with walls excluded.

- `Square.construction_length` proves the unit square construction has length `squareLength = √2 + √(1 + π/3 - √3)`.
- `Wide.construction_length` proves the width-two construction has length `1 + π/3 + √3/2`.
- `rounded_attainments` proves the existence of dissections whose lengths round to the proposed integers.
- `Dissection.length_lower` gives an unconditional projection bound of `min 1 (√(3*a/4))` for every admissible dissection.
- `Dissection.planar_reduction` takes any admissible dissection and proves the existence of a finite embedded graph inside the cuts and walls. Each edge belongs to a simple cycle. Each face agrees with one original piece up to a null set. The sum of the internal edge lengths is at most the original length.
- `ReducedGraph.face_perimeters` counts the internal edges twice. `ReducedGraph.vertical_perimeters` gives total vertical wall length 2. `ReducedGraph.edge_count` gives the alternative between a face with zero wall contact and a connected graph with three more internal edges than interior vertices, in which every cycle contains a wall edge.
- `ReducedGraph.degree_lower` proves that each interior vertex has degree at least two. `ReducedGraph.wall_leaf_bound` proves that the sum of the internal degrees on the walls is at most six, counting each incident edge separately.
- `lower_iff_graphs` proves equivalence of the lower bounds for the original problem and the finite graphs. `square_reduction_iff_graphs` and `wide_reduction_iff_graphs` specialise it to the two targets.
- `SquareCases.lower` and `WideCases.lower` give the sharp lower bounds for the geometric data in `Cases.lean`.

The entry point `Ritangle2020.lean` proves the following theorems without additional hypotheses.

```lean
theorem square_reduction : SquareReduction
theorem wide_reduction : WideReduction
theorem square_minimum : IsMinimum 1 squareLength
theorem wide_minimum : IsMinimum 2 wideLength
theorem finalQuestion : FinalQuestion 19756 29132
```

The exact minima round to **1.9756** and **2.9132**. The lower bounds `square_lower` and `wide_lower` apply to every dissection of the corresponding rectangle. The original reduction propositions quantify over strictly shorter competitors. The graph bounds exclude all such competitors, so the two equivalences prove the reduction propositions directly. The proof of `finalQuestion` combines the unconditional minima with the rounding theorems.

## Relation to the paper

| Paper | Modules | Checked results |
|---|---|---|
| §§1–2 | `Constants`, `SquareConstruction`, `WideConstruction` | Rounding, constructions, exact areas, connected components and Hausdorff lengths |
| §3.1 | `Phase`, `Index`, `Walks`, `BallWalks`, `LoopExtraction` | Closed sets of finite length admit simple Lipschitz separators with nonzero winding difference |
| §3.1 | `Transverse`, `Crossing`, `ArcSeparation`, `Excursions`, `Cycles`, `Network`, `Reduction` | Finite subdivision, cycles, separation of the four marks, exact areas and length control |
| §3.2 | `Span`, `FaceBoundary`, `FaceIncidence`, `FaceLimit` | Span inequalities, face incidence and the two perimeter sums |
| §3.3 | `BaseFaces`, `FaceGrowth`, `JoinLift`, `EulerFormula`, `InteriorCycle`, `GraphCount`, `Degrees` | Edge insertion, Euler count, wall contact, interior degrees and the six-leaf upper bound |
| §§3–5 | `ArcLength`, `SpeedLength`, `EdgeArms`, `PlanarReduction` | Exact equality of integrated speed and Hausdorff length on simple arms, and a single graph witness for the later estimates |
| §3.2 | `RelativeIso`, `WallContact` | Isoperimetry with up to two free walls and positive wall contact for every face of a shorter competitor |
| §3.3 | `Forest`, `TreeFaces`, `TreeIntervals`, `TreeOrder`, `OrderedArms` | Acyclicity, branch classification, cyclic leaf order and counting boundary intervals |
| §§3–5 | `PathIntegral`, `GreenSlice`, `GreenTurn`, `GreenDomain`, `Green`, `Crosscut`, `WallPath`, `FrameCCW`, `RouteAreas` | Signed area by slicing, the two sides of a simple cut, and the area enclosed between ordered leaves |
| §4 | `Corner`, `CornerArea`, `CornerWulff`, `FourCorners`, `SquareRepeat` | Support function, area of the four-disc set, marked corner inequality and all square wall assignments |
| §5 | `Arm`, `Cases`, `Isoperimetric`, `WallEstimates`, `TreeEstimates`, `Tripod`, `TwoVertical`, `MissingHorizontal`, `WideFour` | Path and perimeter inequalities, the three-leaf tree, and the width-two wall assignments |
| §6 | `Mixed`, `MixedPaths` | Asymmetric estimate from absolutely continuous paths, area identities and perimeter bounds |
| §7 | `EndEstimates`, `EndPaths`, `Connector` | Signed area estimate, height and tilt bounds, changing weights on arms, and the unit-speed parametrisation in chord coordinates |
| §§6–7 | `SpecialCases` | Assembly of the mixed and two-end data from the ordered arms, including both bridge orientations |
| Main theorem | `GraphBounds`, `Ritangle2020` | Sharp graph bounds, global optimality and both rounded answers |
| Appendix A | `IntegralTable`, `Constants` | All nine integral bounds and rational comparisons in Lean |

The integral table uses a polynomial through degree 16 for the integrand. Squaring it bounds the remainder. The proof of the quadratic estimate for the end configuration uses a direct inequality for the two square roots and integrates a supporting line for the derivative of `U`.

## Proof of the graph reduction

The proof uses the quotient of directions from two marked points. A real lift of this circle-valued function on the closed set would extend to a lift of the identity on a circle surrounding a bounded complementary component. This is impossible. In a finite cover by balls, each point can be reached from a base point in its component by a walk of length at most twice the sum of the radii. If every loop of at most three times this bound had zero winding difference, continuation along such walks would give a continuous lift. This yields uniformly Lipschitz loops in arbitrarily small neighbourhoods of the closed set.

The limit has nonzero winding difference by stability under uniform approximation. Minimising the Lipschitz constant and splitting at any repeated point gives a simple loop. The auxiliary module `DiscBoundary` also proves the finite circular arc approximation used in the paper.

For an excursion with endpoints joined in the old graph, one coordinate has nonzero derivative at some interior parameter. A short transverse segment then crosses the arc just once. Closing the arc by a path in the old graph gives a winding difference between the ends of this segment. Thus each new excursion either joins two components or separates two marks. This proves finiteness and permits subdivision at all common endpoints.

The upper bound on face incidence uses two phase functions. Adding one arc to the graph introduces at most one integer discrepancy in their lifts. A nontrivial product of powers therefore still lifts after adding the arc. Three new faces in the same old component would obstruct every such product. Together with the transverse crossing proof, this yields exactly two incident faces at every interior point except finitely many vertices.

The Euler proof inserts the internal edges in arbitrary order, starting with the walls and marked vertices. An insertion either increases the face count by one or decreases the component count by one. A cycle of internal edges would enclose a face with zero wall contact. If every face has positive wall contact, the graph is connected and the four-face edge count follows.

## From finite graphs to sharp bounds

The isoperimetric proof in `RelativeIso` uses directional slicing and a divergence bound. Averaging over reflections allows one or two adjacent walls to be free. In the width-two case, the exclusion of a face with zero wall contact uses the sum of the vertical wall lengths and the projection estimates for the other faces.

Splitting wall contacts by incident edge turns the internal graph into a forest. The order of the leaves along the rectangle fixes the possible pairings. A path between two leaves separates the rectangle into two open sides. Each successive wall interval on one side contributes at least one original piece to its area. In a four-leaf tree the two bounds add to the full rectangle area, giving exact areas. The signed moments follow by applying the slicing formula to the path closed by the counterclockwise wall arc.

For the square corner estimate, `corner_bound_signed_area` integrates a calibration using the horizontal width of the four-disc intersection. Scaling by the maximum height gives the weighted bound for a path marked at its junction. The signed projection of the connector then combines the two opposite corners.

For width two, the one- and two-wall path bounds, the junction estimate and the exact signed moments give all the inputs to the scalar estimates. In particular, `SpecialCases` constructs the data used by `MixedPaths.lower` and `EndPaths.lower`. The final case split is in `ReducedGraph.wide_graph`.

## Checking

From the project directory, a standard Lake setup can use

```
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

On Windows, `.\check.ps1` checks all modules and runs the axiom audit. It writes local artifacts to `build/`. Pass `-Cache` with the path to a matching Lake packages directory to reuse an existing Mathlib build. The audit prints the axioms and types of the main results, including the unconditional theorem `Ritangle2020.finalQuestion`.
