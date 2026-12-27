import GlobalOptimality.PackedDiscrepancy

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem bound_200_300 {R : ℝ} (hR : 200 ≤ R) (hR' : R ≤ 300) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h := packed_discrepancy (m := 24) (A := 200) (B := 300) (g := 576) (w := 40)
    (low := 40000) (n := 50001) (K := 100000) (a := 12577168000) (d := 314267) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
