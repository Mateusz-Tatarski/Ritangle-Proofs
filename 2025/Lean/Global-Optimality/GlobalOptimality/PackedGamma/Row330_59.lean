import GlobalOptimality.PackedArithmetic

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem rows_330_59 : treeRows 128 340 4096 40 435600 26801 100000 34220912880 78549 59 1 = true := by
  decide +kernel

end GlobalOptimality.MeshCount.Packed
