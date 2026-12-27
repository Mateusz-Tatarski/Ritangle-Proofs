import GlobalOptimality.BatchDiscrepancy

namespace GlobalOptimality.MeshCount

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem checked_75 : batchedDiscrepancy 16 76 540 1448930 1443569
    [(1443985, 17755), (1444480, 17760), (1445093, 17766), (1445929, 17774), (1446400, 17784), 
     (1446785, 17790), (1447009, 17795), (1447168, 17798), (1447426, 17799), 
     (1447874, 17803), (1448065, 17808), (1448257, 17811), (1448705, 17813), 
     (1448930, 17818)] = true := by
  decide +kernel

theorem discrepancy_75_23 {R : ℝ} (hR : 75 ≤ R) (hR' : R ≤ 75.23) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  by_cases h : R ≤ 75.1
  · exact discrepancy_start hR h
  have hm := batchedDiscrepancy_sound (R := R) (by decide) checked_75
    (by linarith) (by norm_num; linarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith)
  exact hm.mono le_rfl (by norm_num)

end GlobalOptimality.MeshCount
