import GlobalOptimality.PackedGamma.Band300

/-! # The initial interval of the band starting at 300

Use the full closed-band estimate to avoid a second evaluation of
the translated-disc mesh on this short interval.
-/

namespace GlobalOptimality.MeshCount

theorem discrepancy_300_009 {R : ℝ} (hR : 300 ≤ R) (hR' : R ≤ 300.009) :
    SiteCap R (3.141592 * R^2 + 0.285*R) := by
  exact (Packed.gamma_300 hR (by linarith)).mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount
