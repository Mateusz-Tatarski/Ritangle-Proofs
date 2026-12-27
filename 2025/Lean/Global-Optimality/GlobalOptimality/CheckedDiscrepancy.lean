import GlobalOptimality.PackedGamma
import GlobalOptimality.Discrepancy200
import GlobalOptimality.Discrepancy300
import GlobalOptimality.Discrepancy330
import GlobalOptimality.Discrepancy340

/-! # Bounded-disc estimates via the initial and residual strips

The full-band estimates also supply all the residual ranges in
the earlier subdivision. -/

namespace GlobalOptimality
open FinalDensity

def ResidualCounts : Prop :=
  ∀ R : ℝ, 200 ≤ R → R < 345 → 200.2 < R → (R < 300 ∨ 300.009 < R) →
    (R < 330 ∨ 330.0195 < R) → (R < 340 ∨ 340.013 < R) →
    ∀ b ∈ bands, b.Contains R → SiteCap R (3.141592*R^2 + (b.gamma:ℝ)/1000*R)

theorem residualCounts : ResidualCounts := by
  intro R hR hR' _ _ _ _ b hb hband
  exact packedBoundedCounts.final hR hR' hb hband

theorem ResidualCounts.final (h : ResidualCounts) {R : ℝ} (hR : 200 ≤ R) (hR' : R < 345)
    {b : Band} (hb : b ∈ bands) (hband : b.Contains R) :
    SiteCap R (3.141592*R^2 + (b.gamma:ℝ)/1000*R) := by
  by_cases h₀ : R ≤ 200.2
  · simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num [Band.Contains, band200, band300,
      band330, band340] at hband ⊢
    · exact (MeshCount.discrepancy_200_20 hR h₀).mono le_rfl (by norm_num)
    all_goals linarith
  by_cases h₃ : R < 300 ∨ 300.009 < R
  case neg =>
    push Not at h₃
    simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num [Band.Contains, band200, band300,
      band330, band340] at hband ⊢
    · linarith
    · exact (MeshCount.discrepancy_300_009 h₃.1 h₃.2).mono le_rfl (by norm_num)
    all_goals linarith
  by_cases h₄ : R < 330 ∨ 330.0195 < R
  case neg =>
    push Not at h₄
    simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num [Band.Contains, band200, band300,
      band330, band340] at hband ⊢
    · linarith
    · linarith
    · exact (MeshCount.discrepancy_330_0195 h₄.1 h₄.2).mono le_rfl (by norm_num)
    · linarith
  by_cases h₁ : R < 340 ∨ 340.013 < R
  · exact h R hR hR' (lt_of_not_ge h₀) h₃ h₄ h₁ b hb hband
  push Not at h₁
  simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> norm_num [Band.Contains, band200, band300,
    band330, band340] at hband ⊢
  · linarith
  · linarith
  · linarith
  · exact (MeshCount.discrepancy_340_013 h₁.1 h₁.2).mono le_rfl (by norm_num)

theorem BoundedCounts.of_certificates (h : ResidualCounts) : BoundedCounts where
  small hR hR' := MeshCount.Packed.bounded hR hR'.le
  final := h.final

end GlobalOptimality
