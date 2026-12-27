import GlobalOptimality.PackedDiscrepancy

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem bound_100_120 {R : ℝ} (hR : 100 ≤ R) (hR' : R ≤ 120) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h := packed_discrepancy (m := 48) (A := 100) (B := 120) (g := 576) (w := 40)
    (low := 40000) (n := 17601) (K := 100000) (a := 3146992000) (d := 78601) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
