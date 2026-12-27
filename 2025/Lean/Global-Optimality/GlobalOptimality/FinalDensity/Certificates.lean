import GlobalOptimality.FinalDensity.Data

/-! # The last density comparison

This file verifies the arithmetic in the final exclusion of the paper. Each
of the four larger radius bands uses the maximum discrepancy coefficient
from the constituent five-unit bands. The same 582 squared-radius intervals
are used in each. The hypotheses of the exclusion theorem are the geometric
count, packing and area estimates in §13.5.
-/

namespace GlobalOptimality.FinalDensity

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem band200_checked : band200.check = true := by decide +kernel
theorem band300_checked : band300.check = true := by decide +kernel
theorem band330_checked : band330.check = true := by decide +kernel
theorem band340_checked : band340.check = true := by decide +kernel

def bands : List Band := [band200, band300, band330, band340]

theorem bands_cover {R : ℝ} (hlo : 200 ≤ R) (hhi : R < 345) :
    ∃ b ∈ bands, b.Contains R ∧ b.check = true := by
  by_cases h₁ : R < 300
  · exact ⟨band200, by simp [bands], by norm_num [Band.Contains, band200]; exact ⟨hlo, h₁⟩,
      band200_checked⟩
  by_cases h₂ : R < 330
  · exact ⟨band300, by simp [bands], by
      norm_num [Band.Contains, band300]
      exact ⟨le_of_not_gt h₁, h₂⟩,
      band300_checked⟩
  by_cases h₃ : R < 340
  · exact ⟨band330, by simp [bands], by
      norm_num [Band.Contains, band330]
      exact ⟨le_of_not_gt h₂, h₃⟩,
      band330_checked⟩
  exact ⟨band340, by simp [bands], by
    norm_num [Band.Contains, band340]
    exact ⟨le_of_not_gt h₃, hhi⟩,
    band340_checked⟩

/-- The geometric input needed for the final density test. For a particular
pair of radii, only the bands and rows containing them are relevant. -/
def GeometricEstimates (R q P : ℝ) : Prop :=
  ∀ b ∈ bands, b.Contains R → ∀ r ∈ b.rows, r.Contains q →
    ∃ Q E T v, Estimates r b.upper b.gamma b.gap R P Q E T v

/-- The full rectangle of §13 is excluded by the three density estimates. -/
theorem score_lt_of_estimates {R q P : ℝ}
    (hR : 200 ≤ R) (hR' : R < 345) (hq : 25 / 2 ≤ q) (hq' : q < 196)
    (he : GeometricEstimates R q P) : P < 322.23 := by
  obtain ⟨b, hb, hbound, hcheck⟩ := bands_cover hR hR'
  exact Band.excludes hcheck hq hq' (he b hb hbound)

end GlobalOptimality.FinalDensity
