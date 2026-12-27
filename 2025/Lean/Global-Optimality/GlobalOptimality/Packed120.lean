import GlobalOptimality.PackedDiscrepancy

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem bound_120_150 {R : ℝ} (hR : 120 ≤ R) (hR' : R ≤ 150) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h := packed_discrepancy (m := 24) (A := 120) (B := 150) (g := 576) (w := 40)
    (low := 14400) (n := 8101) (K := 100000) (a := 4530372480) (d := 314359) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
