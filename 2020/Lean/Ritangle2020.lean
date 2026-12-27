module

public import Ritangle2020.SquareConstruction
public import Ritangle2020.WideConstruction
public import Ritangle2020.Projection
public import Ritangle2020.Cases
public import Ritangle2020.MixedPaths
public import Ritangle2020.EndPaths
public import Ritangle2020.ArcLength
public import Ritangle2020.Separators
public import Ritangle2020.PlanarReduction
public import Ritangle2020.Degrees
public import Ritangle2020.DiscBoundary
public import Ritangle2020.GraphBounds

@[expose] public section

/-!
# Ritangle 2020

The two sharp length bounds hold for arbitrary closed cuts satisfying
the original dissection hypotheses. The constructions attain both bounds.
-/

namespace Ritangle2020

theorem square_attained : squareLength ∈ Set.range (Dissection.length (a := 1)) :=
  ⟨Square.construction, Square.construction_length⟩

theorem wide_attained : wideLength ∈ Set.range (Dissection.length (a := 2)) :=
  ⟨Wide.construction, Wide.construction_length⟩

theorem rounded_attainments :
    (∃ D : Dissection 1, round (10000*D.length) = 19756) ∧
    (∃ D : Dissection 2, round (10000*D.length) = 29132) := by
  exact ⟨⟨Square.construction, by rw [Square.construction_length, square_round]⟩,
    ⟨Wide.construction, by rw [Wide.construction_length]; exact wide_round⟩⟩

/-- The geometric input is only needed for a competitor strictly below the
proposed length. A subnetwork with length at most that of the cuts suffices. -/
def SquareReduction : Prop :=
  ∀ D : Dissection 1, D.length < squareLength →
    ∃ L : ℝ, L ≤ D.length ∧ SquareCases L

def WideReduction : Prop :=
  ∀ D : Dissection 2, D.length < wideLength →
    ∃ L : ℝ, L ≤ D.length ∧ WideCases L

/-- The bounds on the scalar cases make each reduction equivalent to a
lower bound on the sum of the internal edge lengths of the finite graphs. -/
theorem square_reduction_iff_graphs :
    SquareReduction ↔ ∀ (D : Dissection 1) (R : ReducedGraph D),
      squareLength ≤ ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x := by
  rw [← lower_iff_graphs]
  constructor
  · intro h D
    by_contra! lt
    obtain ⟨L,hL,hcase⟩ := h D lt
    exact lt.not_ge (hcase.lower.trans hL)
  · exact fun h D lt => (lt.not_ge (h D)).elim

theorem wide_reduction_iff_graphs :
    WideReduction ↔ ∀ (D : Dissection 2) (R : ReducedGraph D),
      wideLength ≤ ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x := by
  rw [← lower_iff_graphs]
  constructor
  · intro h D
    by_contra! lt
    obtain ⟨L,hL,hcase⟩ := h D lt
    exact lt.not_ge (hcase.lower.trans hL)
  · exact fun h D lt => (lt.not_ge (h D)).elim

theorem square_minimum_of_reduction (h : SquareReduction) : IsMinimum 1 squareLength := by
  refine ⟨square_attained, ?_⟩
  rintro _ ⟨D, rfl⟩
  by_contra! lt
  obtain ⟨L, hL, hcase⟩ := h D lt
  exact lt.not_ge (hcase.lower.trans hL)

theorem wide_minimum_of_reduction (h : WideReduction) : IsMinimum 2 wideLength := by
  refine ⟨wide_attained, ?_⟩
  rintro _ ⟨D, rfl⟩
  by_contra! lt
  obtain ⟨L, hL, hcase⟩ := h D lt
  exact lt.not_ge (hcase.lower.trans hL)

theorem finalQuestion_of_reductions (hs : SquareReduction) (hw : WideReduction) :
    FinalQuestion 19756 29132 :=
  ⟨⟨squareLength, square_minimum_of_reduction hs, square_round⟩,
    ⟨wideLength, wide_minimum_of_reduction hw, wide_round⟩⟩

theorem square_reduction : SquareReduction :=
  square_reduction_iff_graphs.mpr fun _ R => R.square_graph

theorem wide_reduction : WideReduction :=
  wide_reduction_iff_graphs.mpr fun _ R => R.wide_graph

theorem square_minimum : IsMinimum 1 squareLength := by
  refine ⟨square_attained, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact square_lower D

theorem wide_minimum : IsMinimum 2 wideLength := by
  refine ⟨wide_attained, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact wide_lower D

/-- Both answers in the units of the original problem. -/
theorem finalQuestion : FinalQuestion 19756 29132 :=
  ⟨⟨squareLength, square_minimum, square_round⟩,
    ⟨wideLength, wide_minimum, wide_round⟩⟩

end Ritangle2020
