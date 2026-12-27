import GlobalOptimality.RadiusCases
import GlobalOptimality.FinalDensity.Certificates

/-! # Bounded translated-disc estimates -/

namespace GlobalOptimality
open FinalDensity

/-- The two translated-disc bounds from Sections 6 and 13. The first
applies throughout the bounded range. The second uses the discrepancy
coefficient for the band containing the actual radius. -/
structure BoundedCounts : Prop where
  small : ∀ {R : ℝ}, 75 ≤ R → R < 900 → SiteCap R (3.141592*R^2 + 0.54*R)
  final : ∀ {R : ℝ}, 200 ≤ R → R < 345 → ∀ {b : Band}, b ∈ bands → b.Contains R →
    SiteCap R (3.141592*R^2 + (b.gamma:ℝ)/1000*R)



theorem BoundedCounts.coarse (h : BoundedCounts) : BoundedDiscBound := by
  intro R hR hR'
  apply (h.small (by linarith) hR').mono le_rfl
  have hp : 0 ≤ R := by linarith
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg R),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp, hp]

theorem BoundedCounts.arc (h : BoundedCounts) {R : ℝ} (hR : 75 ≤ R) (hR' : R < 900) :
    SiteCap R (Real.pi*R^2 + 2*0.086*Real.pi*R) := by
  apply (h.small hR hR').mono le_rfl
  have hp : 0 ≤ R := by linarith
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg R),
    mul_le_mul_of_nonneg_right Real.pi_gt_d6.le hp, hp]



end GlobalOptimality
