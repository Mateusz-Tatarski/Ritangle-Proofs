import GlobalOptimality.WideRows

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private theorem wide_500_0 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 0 1 = true := by
  decide +kernel

private theorem wide_500_1 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 1 1 = true := by
  decide +kernel

private theorem wide_500_2 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 2 1 = true := by
  decide +kernel

private theorem wide_500_3 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 3 1 = true := by
  decide +kernel

private theorem wide_500_4 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 4 1 = true := by
  decide +kernel

private theorem wide_500_5 : wideRows 12 600 144 40 250000 110001 100000 78566800000 314208 5 1 = true := by
  decide +kernel

theorem bound_500_600 {R : ℝ} (hR : 500 ≤ R) (hR' : R ≤ 600) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h0 := wide_500_0
  have h1 := wideRows_join (start := 0) (len₁ := 1) (len₂ := 1) h0 wide_500_1
  have h2 := wideRows_join (start := 0) (len₁ := 2) (len₂ := 1) h1 wide_500_2
  have h3 := wideRows_join (start := 0) (len₁ := 3) (len₂ := 1) h2 wide_500_3
  have h4 := wideRows_join (start := 0) (len₁ := 4) (len₂ := 1) h3 wide_500_4
  have h5 := wideRows_join (start := 0) (len₁ := 5) (len₂ := 1) h4 wide_500_5
  have hc : centreRows 12 600 144 40 250000 110001 100000 78566800000 314208 0 6 = true := by
    rw [← wideRows_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h5
  have h := packed_discrepancy (m := 12) (A := 500) (B := 600) (g := 144) (w := 40)
    (low := 250000) (n := 110001) (K := 100000) (a := 78566800000) (d := 314208) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (centreRows_check hc)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
