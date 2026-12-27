import GlobalOptimality.PackedDiscrepancy

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem bound_150_200 {R : ℝ} (hR : 150 ≤ R) (hR' : R ≤ 200) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h := packed_discrepancy (m := 20) (A := 150) (B := 200) (g := 400) (w := 40)
    (low := 22500) (n := 17501) (K := 100000) (a := 7076682000) (d := 314313) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
