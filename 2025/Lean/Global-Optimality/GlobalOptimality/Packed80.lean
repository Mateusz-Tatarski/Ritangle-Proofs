import GlobalOptimality.PackedDiscrepancy

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem bound_80_90 {R : ℝ} (hR : 80 ≤ R) (hR' : R ≤ 90) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h := packed_discrepancy (m := 40) (A := 80) (B := 90) (g := 400) (w := 40)
    (low := 25600) (n := 6801) (K := 100000) (a := 2014938880) (d := 78619) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
