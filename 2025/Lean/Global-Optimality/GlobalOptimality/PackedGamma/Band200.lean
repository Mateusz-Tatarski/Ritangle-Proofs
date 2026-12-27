import GlobalOptimality.PackedTree
import GlobalOptimality.PackedGamma.Row200_00
import GlobalOptimality.PackedGamma.Row200_09
import GlobalOptimality.PackedGamma.Row200_12
import GlobalOptimality.PackedGamma.Row200_15
import GlobalOptimality.PackedGamma.Row200_17
import GlobalOptimality.PackedGamma.Row200_19
import GlobalOptimality.PackedGamma.Row200_21
import GlobalOptimality.PackedGamma.Row200_23
import GlobalOptimality.PackedGamma.Row200_24
import GlobalOptimality.PackedGamma.Row200_25
import GlobalOptimality.PackedGamma.Row200_26
import GlobalOptimality.PackedGamma.Row200_27
import GlobalOptimality.PackedGamma.Row200_28
import GlobalOptimality.PackedGamma.Row200_29
import GlobalOptimality.PackedGamma.Row200_30
import GlobalOptimality.PackedGamma.Row200_31
import GlobalOptimality.PackedGamma.Row200_32
import GlobalOptimality.PackedGamma.Row200_33
import GlobalOptimality.PackedGamma.Row200_34
import GlobalOptimality.PackedGamma.Row200_35
import GlobalOptimality.PackedGamma.Row200_36
import GlobalOptimality.PackedGamma.Row200_37
import GlobalOptimality.PackedGamma.Row200_38
import GlobalOptimality.PackedGamma.Row200_39
import GlobalOptimality.PackedGamma.Row200_40
import GlobalOptimality.PackedGamma.Row200_41
import GlobalOptimality.PackedGamma.Row200_42
import GlobalOptimality.PackedGamma.Row200_43
import GlobalOptimality.PackedGamma.Row200_44
import GlobalOptimality.PackedGamma.Row200_45
import GlobalOptimality.PackedGamma.Row200_46
import GlobalOptimality.PackedGamma.Row200_47
import GlobalOptimality.PackedGamma.Row200_48
import GlobalOptimality.PackedGamma.Row200_49
import GlobalOptimality.PackedGamma.Row200_50
import GlobalOptimality.PackedGamma.Row200_51
import GlobalOptimality.PackedGamma.Row200_52
import GlobalOptimality.PackedGamma.Row200_53
import GlobalOptimality.PackedGamma.Row200_54
import GlobalOptimality.PackedGamma.Row200_55
import GlobalOptimality.PackedGamma.Row200_56
import GlobalOptimality.PackedGamma.Row200_57
import GlobalOptimality.PackedGamma.Row200_58
import GlobalOptimality.PackedGamma.Row200_59
import GlobalOptimality.PackedGamma.Row200_60
import GlobalOptimality.PackedGamma.Row200_61
import GlobalOptimality.PackedGamma.Row200_62
import GlobalOptimality.PackedGamma.Row200_63

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000

theorem gamma_200 {R : ℝ} (hR : 200 ≤ R) (hR' : R ≤ 300) :
    SiteCap R (3.141592*R^2 + 372/1000*R) := by
  have h0 := rows_200_00
  have h1 := treeRows_join (start := 0) (len₁ := 9) (len₂ := 3) h0 rows_200_09
  have h2 := treeRows_join (start := 0) (len₁ := 12) (len₂ := 3) h1 rows_200_12
  have h3 := treeRows_join (start := 0) (len₁ := 15) (len₂ := 2) h2 rows_200_15
  have h4 := treeRows_join (start := 0) (len₁ := 17) (len₂ := 2) h3 rows_200_17
  have h5 := treeRows_join (start := 0) (len₁ := 19) (len₂ := 2) h4 rows_200_19
  have h6 := treeRows_join (start := 0) (len₁ := 21) (len₂ := 2) h5 rows_200_21
  have h7 := treeRows_join (start := 0) (len₁ := 23) (len₂ := 1) h6 rows_200_23
  have h8 := treeRows_join (start := 0) (len₁ := 24) (len₂ := 1) h7 rows_200_24
  have h9 := treeRows_join (start := 0) (len₁ := 25) (len₂ := 1) h8 rows_200_25
  have h10 := treeRows_join (start := 0) (len₁ := 26) (len₂ := 1) h9 rows_200_26
  have h11 := treeRows_join (start := 0) (len₁ := 27) (len₂ := 1) h10 rows_200_27
  have h12 := treeRows_join (start := 0) (len₁ := 28) (len₂ := 1) h11 rows_200_28
  have h13 := treeRows_join (start := 0) (len₁ := 29) (len₂ := 1) h12 rows_200_29
  have h14 := treeRows_join (start := 0) (len₁ := 30) (len₂ := 1) h13 rows_200_30
  have h15 := treeRows_join (start := 0) (len₁ := 31) (len₂ := 1) h14 rows_200_31
  have h16 := treeRows_join (start := 0) (len₁ := 32) (len₂ := 1) h15 rows_200_32
  have h17 := treeRows_join (start := 0) (len₁ := 33) (len₂ := 1) h16 rows_200_33
  have h18 := treeRows_join (start := 0) (len₁ := 34) (len₂ := 1) h17 rows_200_34
  have h19 := treeRows_join (start := 0) (len₁ := 35) (len₂ := 1) h18 rows_200_35
  have h20 := treeRows_join (start := 0) (len₁ := 36) (len₂ := 1) h19 rows_200_36
  have h21 := treeRows_join (start := 0) (len₁ := 37) (len₂ := 1) h20 rows_200_37
  have h22 := treeRows_join (start := 0) (len₁ := 38) (len₂ := 1) h21 rows_200_38
  have h23 := treeRows_join (start := 0) (len₁ := 39) (len₂ := 1) h22 rows_200_39
  have h24 := treeRows_join (start := 0) (len₁ := 40) (len₂ := 1) h23 rows_200_40
  have h25 := treeRows_join (start := 0) (len₁ := 41) (len₂ := 1) h24 rows_200_41
  have h26 := treeRows_join (start := 0) (len₁ := 42) (len₂ := 1) h25 rows_200_42
  have h27 := treeRows_join (start := 0) (len₁ := 43) (len₂ := 1) h26 rows_200_43
  have h28 := treeRows_join (start := 0) (len₁ := 44) (len₂ := 1) h27 rows_200_44
  have h29 := treeRows_join (start := 0) (len₁ := 45) (len₂ := 1) h28 rows_200_45
  have h30 := treeRows_join (start := 0) (len₁ := 46) (len₂ := 1) h29 rows_200_46
  have h31 := treeRows_join (start := 0) (len₁ := 47) (len₂ := 1) h30 rows_200_47
  have h32 := treeRows_join (start := 0) (len₁ := 48) (len₂ := 1) h31 rows_200_48
  have h33 := treeRows_join (start := 0) (len₁ := 49) (len₂ := 1) h32 rows_200_49
  have h34 := treeRows_join (start := 0) (len₁ := 50) (len₂ := 1) h33 rows_200_50
  have h35 := treeRows_join (start := 0) (len₁ := 51) (len₂ := 1) h34 rows_200_51
  have h36 := treeRows_join (start := 0) (len₁ := 52) (len₂ := 1) h35 rows_200_52
  have h37 := treeRows_join (start := 0) (len₁ := 53) (len₂ := 1) h36 rows_200_53
  have h38 := treeRows_join (start := 0) (len₁ := 54) (len₂ := 1) h37 rows_200_54
  have h39 := treeRows_join (start := 0) (len₁ := 55) (len₂ := 1) h38 rows_200_55
  have h40 := treeRows_join (start := 0) (len₁ := 56) (len₂ := 1) h39 rows_200_56
  have h41 := treeRows_join (start := 0) (len₁ := 57) (len₂ := 1) h40 rows_200_57
  have h42 := treeRows_join (start := 0) (len₁ := 58) (len₂ := 1) h41 rows_200_58
  have h43 := treeRows_join (start := 0) (len₁ := 59) (len₂ := 1) h42 rows_200_59
  have h44 := treeRows_join (start := 0) (len₁ := 60) (len₂ := 1) h43 rows_200_60
  have h45 := treeRows_join (start := 0) (len₁ := 61) (len₂ := 1) h44 rows_200_61
  have h46 := treeRows_join (start := 0) (len₁ := 62) (len₂ := 1) h45 rows_200_62
  have h47 := treeRows_join (start := 0) (len₁ := 63) (len₂ := 1) h46 rows_200_63
  have ht := h47
  have hc : centreRows 128 300 4096 40 160000 200001 100000 12573808000 78558 0 64 = true := by
    rw [← treeRows_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
    exact ht
  exact packed_discrepancy (m := 128) (A := 200) (B := 300) (g := 4096) (w := 40)
    (low := 160000) (n := 200001) (K := 100000) (a := 12573808000) (d := 78558) (gamma := 372)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (centreRows_check hc)
    (by simpa using hR) (by simpa using hR')

end GlobalOptimality.MeshCount.Packed
