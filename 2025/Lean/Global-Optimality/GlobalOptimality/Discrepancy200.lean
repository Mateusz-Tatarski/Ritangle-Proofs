import GlobalOptimality.PackedGamma.Band200

/-! # The initial interval of the band starting at 200

Use the full closed-band estimate to avoid a second evaluation of
the translated-disc mesh on this short interval.
-/

namespace GlobalOptimality.MeshCount

theorem discrepancy_200_20 {R : ℝ} (hR : 200 ≤ R) (hR' : R ≤ 200.2) :
    SiteCap R (3.141592 * R^2 + 0.372*R) := by
  exact (Packed.gamma_200 hR (by linarith)).mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount
