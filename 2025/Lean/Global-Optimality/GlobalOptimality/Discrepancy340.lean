import GlobalOptimality.PackedGamma.Band340

/-! # The initial interval of the band starting at 340

Use the full closed-band estimate to avoid a second evaluation of
the translated-disc mesh on this short interval.
-/

namespace GlobalOptimality.MeshCount

theorem discrepancy_340_013 {R : ℝ} (hR : 340 ≤ R) (hR' : R ≤ 340.013) :
    SiteCap R (3.141592 * R^2 + 0.253*R) := by
  exact (Packed.gamma_340 hR (by linarith)).mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount
