import GlobalOptimality.PackedTree
import GlobalOptimality.PackedGamma.Row300_00
import GlobalOptimality.PackedGamma.Row300_09
import GlobalOptimality.PackedGamma.Row300_12
import GlobalOptimality.PackedGamma.Row300_15
import GlobalOptimality.PackedGamma.Row300_17
import GlobalOptimality.PackedGamma.Row300_19
import GlobalOptimality.PackedGamma.Row300_21
import GlobalOptimality.PackedGamma.Row300_23
import GlobalOptimality.PackedGamma.Row300_24
import GlobalOptimality.PackedGamma.Row300_25
import GlobalOptimality.PackedGamma.Row300_26
import GlobalOptimality.PackedGamma.Row300_27
import GlobalOptimality.PackedGamma.Row300_28
import GlobalOptimality.PackedGamma.Row300_29
import GlobalOptimality.PackedGamma.Row300_30
import GlobalOptimality.PackedGamma.Row300_31
import GlobalOptimality.PackedGamma.Row300_32
import GlobalOptimality.PackedGamma.Row300_33
import GlobalOptimality.PackedGamma.Row300_34
import GlobalOptimality.PackedGamma.Row300_35
import GlobalOptimality.PackedGamma.Row300_36
import GlobalOptimality.PackedGamma.Row300_37
import GlobalOptimality.PackedGamma.Row300_38
import GlobalOptimality.PackedGamma.Row300_39
import GlobalOptimality.PackedGamma.Row300_40
import GlobalOptimality.PackedGamma.Row300_41
import GlobalOptimality.PackedGamma.Row300_42
import GlobalOptimality.PackedGamma.Row300_43
import GlobalOptimality.PackedGamma.Row300_44
import GlobalOptimality.PackedGamma.Row300_45
import GlobalOptimality.PackedGamma.Row300_46
import GlobalOptimality.PackedGamma.Row300_47
import GlobalOptimality.PackedGamma.Row300_48
import GlobalOptimality.PackedGamma.Row300_49
import GlobalOptimality.PackedGamma.Row300_50
import GlobalOptimality.PackedGamma.Row300_51
import GlobalOptimality.PackedGamma.Row300_52
import GlobalOptimality.PackedGamma.Row300_53
import GlobalOptimality.PackedGamma.Row300_54
import GlobalOptimality.PackedGamma.Row300_55
import GlobalOptimality.PackedGamma.Row300_56
import GlobalOptimality.PackedGamma.Row300_57
import GlobalOptimality.PackedGamma.Row300_58
import GlobalOptimality.PackedGamma.Row300_59
import GlobalOptimality.PackedGamma.Row300_60
import GlobalOptimality.PackedGamma.Row300_61
import GlobalOptimality.PackedGamma.Row300_62
import GlobalOptimality.PackedGamma.Row300_63

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000

theorem gamma_300 {R : ℝ} (hR : 300 ≤ R) (hR' : R ≤ 330) :
    SiteCap R (3.141592*R^2 + 285/1000*R) := by
  have h0 := rows_300_00
  have h1 := treeRows_join (start := 0) (len₁ := 9) (len₂ := 3) h0 rows_300_09
  have h2 := treeRows_join (start := 0) (len₁ := 12) (len₂ := 3) h1 rows_300_12
  have h3 := treeRows_join (start := 0) (len₁ := 15) (len₂ := 2) h2 rows_300_15
  have h4 := treeRows_join (start := 0) (len₁ := 17) (len₂ := 2) h3 rows_300_17
  have h5 := treeRows_join (start := 0) (len₁ := 19) (len₂ := 2) h4 rows_300_19
  have h6 := treeRows_join (start := 0) (len₁ := 21) (len₂ := 2) h5 rows_300_21
  have h7 := treeRows_join (start := 0) (len₁ := 23) (len₂ := 1) h6 rows_300_23
  have h8 := treeRows_join (start := 0) (len₁ := 24) (len₂ := 1) h7 rows_300_24
  have h9 := treeRows_join (start := 0) (len₁ := 25) (len₂ := 1) h8 rows_300_25
  have h10 := treeRows_join (start := 0) (len₁ := 26) (len₂ := 1) h9 rows_300_26
  have h11 := treeRows_join (start := 0) (len₁ := 27) (len₂ := 1) h10 rows_300_27
  have h12 := treeRows_join (start := 0) (len₁ := 28) (len₂ := 1) h11 rows_300_28
  have h13 := treeRows_join (start := 0) (len₁ := 29) (len₂ := 1) h12 rows_300_29
  have h14 := treeRows_join (start := 0) (len₁ := 30) (len₂ := 1) h13 rows_300_30
  have h15 := treeRows_join (start := 0) (len₁ := 31) (len₂ := 1) h14 rows_300_31
  have h16 := treeRows_join (start := 0) (len₁ := 32) (len₂ := 1) h15 rows_300_32
  have h17 := treeRows_join (start := 0) (len₁ := 33) (len₂ := 1) h16 rows_300_33
  have h18 := treeRows_join (start := 0) (len₁ := 34) (len₂ := 1) h17 rows_300_34
  have h19 := treeRows_join (start := 0) (len₁ := 35) (len₂ := 1) h18 rows_300_35
  have h20 := treeRows_join (start := 0) (len₁ := 36) (len₂ := 1) h19 rows_300_36
  have h21 := treeRows_join (start := 0) (len₁ := 37) (len₂ := 1) h20 rows_300_37
  have h22 := treeRows_join (start := 0) (len₁ := 38) (len₂ := 1) h21 rows_300_38
  have h23 := treeRows_join (start := 0) (len₁ := 39) (len₂ := 1) h22 rows_300_39
  have h24 := treeRows_join (start := 0) (len₁ := 40) (len₂ := 1) h23 rows_300_40
  have h25 := treeRows_join (start := 0) (len₁ := 41) (len₂ := 1) h24 rows_300_41
  have h26 := treeRows_join (start := 0) (len₁ := 42) (len₂ := 1) h25 rows_300_42
  have h27 := treeRows_join (start := 0) (len₁ := 43) (len₂ := 1) h26 rows_300_43
  have h28 := treeRows_join (start := 0) (len₁ := 44) (len₂ := 1) h27 rows_300_44
  have h29 := treeRows_join (start := 0) (len₁ := 45) (len₂ := 1) h28 rows_300_45
  have h30 := treeRows_join (start := 0) (len₁ := 46) (len₂ := 1) h29 rows_300_46
  have h31 := treeRows_join (start := 0) (len₁ := 47) (len₂ := 1) h30 rows_300_47
  have h32 := treeRows_join (start := 0) (len₁ := 48) (len₂ := 1) h31 rows_300_48
  have h33 := treeRows_join (start := 0) (len₁ := 49) (len₂ := 1) h32 rows_300_49
  have h34 := treeRows_join (start := 0) (len₁ := 50) (len₂ := 1) h33 rows_300_50
  have h35 := treeRows_join (start := 0) (len₁ := 51) (len₂ := 1) h34 rows_300_51
  have h36 := treeRows_join (start := 0) (len₁ := 52) (len₂ := 1) h35 rows_300_52
  have h37 := treeRows_join (start := 0) (len₁ := 53) (len₂ := 1) h36 rows_300_53
  have h38 := treeRows_join (start := 0) (len₁ := 54) (len₂ := 1) h37 rows_300_54
  have h39 := treeRows_join (start := 0) (len₁ := 55) (len₂ := 1) h38 rows_300_55
  have h40 := treeRows_join (start := 0) (len₁ := 56) (len₂ := 1) h39 rows_300_56
  have h41 := treeRows_join (start := 0) (len₁ := 57) (len₂ := 1) h40 rows_300_57
  have h42 := treeRows_join (start := 0) (len₁ := 58) (len₂ := 1) h41 rows_300_58
  have h43 := treeRows_join (start := 0) (len₁ := 59) (len₂ := 1) h42 rows_300_59
  have h44 := treeRows_join (start := 0) (len₁ := 60) (len₂ := 1) h43 rows_300_60
  have h45 := treeRows_join (start := 0) (len₁ := 61) (len₂ := 1) h44 rows_300_61
  have h46 := treeRows_join (start := 0) (len₁ := 62) (len₂ := 1) h45 rows_300_62
  have h47 := treeRows_join (start := 0) (len₁ := 63) (len₂ := 1) h46 rows_300_63
  have ht := h47
  have hc : centreRows 128 330 4096 40 360000 75601 100000 28282878000 78551 0 64 = true := by
    rw [← treeRows_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
    exact ht
  exact packed_discrepancy (m := 128) (A := 300) (B := 330) (g := 4096) (w := 40)
    (low := 360000) (n := 75601) (K := 100000) (a := 28282878000) (d := 78551) (gamma := 285)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (centreRows_check hc)
    (by simpa using hR) (by simpa using hR')

end GlobalOptimality.MeshCount.Packed
