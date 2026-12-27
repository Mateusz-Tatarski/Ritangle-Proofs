import GlobalOptimality.PackedTree
import GlobalOptimality.PackedGamma.Row330_00
import GlobalOptimality.PackedGamma.Row330_09
import GlobalOptimality.PackedGamma.Row330_12
import GlobalOptimality.PackedGamma.Row330_15
import GlobalOptimality.PackedGamma.Row330_17
import GlobalOptimality.PackedGamma.Row330_19
import GlobalOptimality.PackedGamma.Row330_21
import GlobalOptimality.PackedGamma.Row330_23
import GlobalOptimality.PackedGamma.Row330_24
import GlobalOptimality.PackedGamma.Row330_25
import GlobalOptimality.PackedGamma.Row330_26
import GlobalOptimality.PackedGamma.Row330_27
import GlobalOptimality.PackedGamma.Row330_28
import GlobalOptimality.PackedGamma.Row330_29
import GlobalOptimality.PackedGamma.Row330_30
import GlobalOptimality.PackedGamma.Row330_31
import GlobalOptimality.PackedGamma.Row330_32
import GlobalOptimality.PackedGamma.Row330_33
import GlobalOptimality.PackedGamma.Row330_34
import GlobalOptimality.PackedGamma.Row330_35
import GlobalOptimality.PackedGamma.Row330_36
import GlobalOptimality.PackedGamma.Row330_37
import GlobalOptimality.PackedGamma.Row330_38
import GlobalOptimality.PackedGamma.Row330_39
import GlobalOptimality.PackedGamma.Row330_40
import GlobalOptimality.PackedGamma.Row330_41
import GlobalOptimality.PackedGamma.Row330_42
import GlobalOptimality.PackedGamma.Row330_43
import GlobalOptimality.PackedGamma.Row330_44
import GlobalOptimality.PackedGamma.Row330_45
import GlobalOptimality.PackedGamma.Row330_46
import GlobalOptimality.PackedGamma.Row330_47
import GlobalOptimality.PackedGamma.Row330_48
import GlobalOptimality.PackedGamma.Row330_49
import GlobalOptimality.PackedGamma.Row330_50
import GlobalOptimality.PackedGamma.Row330_51
import GlobalOptimality.PackedGamma.Row330_52
import GlobalOptimality.PackedGamma.Row330_53
import GlobalOptimality.PackedGamma.Row330_54
import GlobalOptimality.PackedGamma.Row330_55
import GlobalOptimality.PackedGamma.Row330_56
import GlobalOptimality.PackedGamma.Row330_57
import GlobalOptimality.PackedGamma.Row330_58
import GlobalOptimality.PackedGamma.Row330_59
import GlobalOptimality.PackedGamma.Row330_60
import GlobalOptimality.PackedGamma.Row330_61
import GlobalOptimality.PackedGamma.Row330_62
import GlobalOptimality.PackedGamma.Row330_63

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000

theorem gamma_330 {R : ℝ} (hR : 330 ≤ R) (hR' : R ≤ 340) :
    SiteCap R (3.141592*R^2 + 272/1000*R) := by
  have h0 := rows_330_00
  have h1 := treeRows_join (start := 0) (len₁ := 9) (len₂ := 3) h0 rows_330_09
  have h2 := treeRows_join (start := 0) (len₁ := 12) (len₂ := 3) h1 rows_330_12
  have h3 := treeRows_join (start := 0) (len₁ := 15) (len₂ := 2) h2 rows_330_15
  have h4 := treeRows_join (start := 0) (len₁ := 17) (len₂ := 2) h3 rows_330_17
  have h5 := treeRows_join (start := 0) (len₁ := 19) (len₂ := 2) h4 rows_330_19
  have h6 := treeRows_join (start := 0) (len₁ := 21) (len₂ := 2) h5 rows_330_21
  have h7 := treeRows_join (start := 0) (len₁ := 23) (len₂ := 1) h6 rows_330_23
  have h8 := treeRows_join (start := 0) (len₁ := 24) (len₂ := 1) h7 rows_330_24
  have h9 := treeRows_join (start := 0) (len₁ := 25) (len₂ := 1) h8 rows_330_25
  have h10 := treeRows_join (start := 0) (len₁ := 26) (len₂ := 1) h9 rows_330_26
  have h11 := treeRows_join (start := 0) (len₁ := 27) (len₂ := 1) h10 rows_330_27
  have h12 := treeRows_join (start := 0) (len₁ := 28) (len₂ := 1) h11 rows_330_28
  have h13 := treeRows_join (start := 0) (len₁ := 29) (len₂ := 1) h12 rows_330_29
  have h14 := treeRows_join (start := 0) (len₁ := 30) (len₂ := 1) h13 rows_330_30
  have h15 := treeRows_join (start := 0) (len₁ := 31) (len₂ := 1) h14 rows_330_31
  have h16 := treeRows_join (start := 0) (len₁ := 32) (len₂ := 1) h15 rows_330_32
  have h17 := treeRows_join (start := 0) (len₁ := 33) (len₂ := 1) h16 rows_330_33
  have h18 := treeRows_join (start := 0) (len₁ := 34) (len₂ := 1) h17 rows_330_34
  have h19 := treeRows_join (start := 0) (len₁ := 35) (len₂ := 1) h18 rows_330_35
  have h20 := treeRows_join (start := 0) (len₁ := 36) (len₂ := 1) h19 rows_330_36
  have h21 := treeRows_join (start := 0) (len₁ := 37) (len₂ := 1) h20 rows_330_37
  have h22 := treeRows_join (start := 0) (len₁ := 38) (len₂ := 1) h21 rows_330_38
  have h23 := treeRows_join (start := 0) (len₁ := 39) (len₂ := 1) h22 rows_330_39
  have h24 := treeRows_join (start := 0) (len₁ := 40) (len₂ := 1) h23 rows_330_40
  have h25 := treeRows_join (start := 0) (len₁ := 41) (len₂ := 1) h24 rows_330_41
  have h26 := treeRows_join (start := 0) (len₁ := 42) (len₂ := 1) h25 rows_330_42
  have h27 := treeRows_join (start := 0) (len₁ := 43) (len₂ := 1) h26 rows_330_43
  have h28 := treeRows_join (start := 0) (len₁ := 44) (len₂ := 1) h27 rows_330_44
  have h29 := treeRows_join (start := 0) (len₁ := 45) (len₂ := 1) h28 rows_330_45
  have h30 := treeRows_join (start := 0) (len₁ := 46) (len₂ := 1) h29 rows_330_46
  have h31 := treeRows_join (start := 0) (len₁ := 47) (len₂ := 1) h30 rows_330_47
  have h32 := treeRows_join (start := 0) (len₁ := 48) (len₂ := 1) h31 rows_330_48
  have h33 := treeRows_join (start := 0) (len₁ := 49) (len₂ := 1) h32 rows_330_49
  have h34 := treeRows_join (start := 0) (len₁ := 50) (len₂ := 1) h33 rows_330_50
  have h35 := treeRows_join (start := 0) (len₁ := 51) (len₂ := 1) h34 rows_330_51
  have h36 := treeRows_join (start := 0) (len₁ := 52) (len₂ := 1) h35 rows_330_52
  have h37 := treeRows_join (start := 0) (len₁ := 53) (len₂ := 1) h36 rows_330_53
  have h38 := treeRows_join (start := 0) (len₁ := 54) (len₂ := 1) h37 rows_330_54
  have h39 := treeRows_join (start := 0) (len₁ := 55) (len₂ := 1) h38 rows_330_55
  have h40 := treeRows_join (start := 0) (len₁ := 56) (len₂ := 1) h39 rows_330_56
  have h41 := treeRows_join (start := 0) (len₁ := 57) (len₂ := 1) h40 rows_330_57
  have h42 := treeRows_join (start := 0) (len₁ := 58) (len₂ := 1) h41 rows_330_58
  have h43 := treeRows_join (start := 0) (len₁ := 59) (len₂ := 1) h42 rows_330_59
  have h44 := treeRows_join (start := 0) (len₁ := 60) (len₂ := 1) h43 rows_330_60
  have h45 := treeRows_join (start := 0) (len₁ := 61) (len₂ := 1) h44 rows_330_61
  have h46 := treeRows_join (start := 0) (len₁ := 62) (len₂ := 1) h45 rows_330_62
  have h47 := treeRows_join (start := 0) (len₁ := 63) (len₂ := 1) h46 rows_330_63
  have ht := h47
  have hc : centreRows 128 340 4096 40 435600 26801 100000 34220912880 78549 0 64 = true := by
    rw [← treeRows_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
    exact ht
  exact packed_discrepancy (m := 128) (A := 330) (B := 340) (g := 4096) (w := 40)
    (low := 435600) (n := 26801) (K := 100000) (a := 34220912880) (d := 78549) (gamma := 272)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (centreRows_check hc)
    (by simpa using hR) (by simpa using hR')

end GlobalOptimality.MeshCount.Packed
