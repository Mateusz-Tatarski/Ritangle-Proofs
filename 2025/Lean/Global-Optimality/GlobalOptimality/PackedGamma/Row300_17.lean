import GlobalOptimality.PackedArithmetic

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem rows_300_17 : treeRows 128 330 4096 40 360000 75601 100000 28282878000 78551 17 2 = true := by
  decide +kernel

end GlobalOptimality.MeshCount.Packed
