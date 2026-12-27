import GlobalOptimality.PackedGamma.Band330

/-! # The initial interval of the band starting at 330

Use the full closed-band estimate to avoid a second evaluation of
the translated-disc mesh on this short interval.
-/

namespace GlobalOptimality.MeshCount

theorem discrepancy_330_0195 {R : ℝ} (hR : 330 ≤ R) (hR' : R ≤ 330.0195) :
    SiteCap R (3.141592 * R^2 + 0.272*R) := by
  exact (Packed.gamma_330 hR (by linarith)).mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount
