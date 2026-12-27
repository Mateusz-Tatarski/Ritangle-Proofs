import GlobalOptimality.Florian

/-! # The two-radius packing inequality from its mixed-face comparison -/

namespace GlobalOptimality.Florian
open Real Finset
open scoped EuclideanGeometry
noncomputable section

/-- The only scalar comparison needed for mixed faces. All distances
are measured in the original length units. -/
def Mixed : Prop :=
  ∀ (u v s : ℝ) (T : Affine.Triangle ℝ ℂ) (a : Fin 3 → ℝ) (z : ℂ),
    0 < u → u ≤ v → 0 ≤ s → s ≤ u →
    (∀ i, a i = u ∨ a i = v) → (∃ i, a i = u) → (∃ i, a i = v) →
    (∀ i, dist z (T.points i) = a i+s) →
    (∀ i j, i ≠ j → a i+a j ≤ dist (T.points i) (T.points j)) →
    (∀ i, ∀ x ∈ segment ℝ (T.points (i+1)) (T.points (i+2)), a i < dist x (T.points i)) →
    (∑ i, a i^2*∠ (T.points (i+1)) (T.points i) (T.points (i+2))) ≤
      florian (u/v)*(dist (T.points 2) (T.points 0)*dist (T.points 1) (T.points 0)*
        sin (∠ (T.points 1) (T.points 0) (T.points 2)))

end
end GlobalOptimality.Florian
