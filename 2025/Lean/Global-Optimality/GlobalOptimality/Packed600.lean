import GlobalOptimality.WideRows

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private theorem wide_600_0 : wideRows 10 750 100 40 360000 202501 100000 113129712000 314199 0 1 = true := by
  decide +kernel

private theorem wide_600_1 : wideRows 10 750 100 40 360000 202501 100000 113129712000 314199 1 1 = true := by
  decide +kernel

private theorem wide_600_2 : wideRows 10 750 100 40 360000 202501 100000 113129712000 314199 2 1 = true := by
  decide +kernel

private theorem wide_600_3 : wideRows 10 750 100 40 360000 202501 100000 113129712000 314199 3 1 = true := by
  decide +kernel

private theorem wide_600_4 : wideRows 10 750 100 40 360000 202501 100000 113129712000 314199 4 1 = true := by
  decide +kernel

theorem bound_600_750 {R : ℝ} (hR : 600 ≤ R) (hR' : R ≤ 750) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  have h0 := wide_600_0
  have h1 := wideRows_join (start := 0) (len₁ := 1) (len₂ := 1) h0 wide_600_1
  have h2 := wideRows_join (start := 0) (len₁ := 2) (len₂ := 1) h1 wide_600_2
  have h3 := wideRows_join (start := 0) (len₁ := 3) (len₂ := 1) h2 wide_600_3
  have h4 := wideRows_join (start := 0) (len₁ := 4) (len₂ := 1) h3 wide_600_4
  have hc : centreRows 10 750 100 40 360000 202501 100000 113129712000 314199 0 5 = true := by
    rw [← wideRows_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h4
  have h := packed_discrepancy (m := 10) (A := 600) (B := 750) (g := 100) (w := 40)
    (low := 360000) (n := 202501) (K := 100000) (a := 113129712000) (d := 314199) (gamma := 540)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (centreRows_check hc)
    (R := R) (by simpa using hR) (by simpa using hR')
  exact h.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount.Packed
