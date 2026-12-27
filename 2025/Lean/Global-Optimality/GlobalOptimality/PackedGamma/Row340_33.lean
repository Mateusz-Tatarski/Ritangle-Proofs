import GlobalOptimality.PackedArithmetic

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem rows_340_33 : treeRows 128 345 4096 40 462400 13701 100000 36325405520 78549 33 1 = true := by
  decide +kernel

end GlobalOptimality.MeshCount.Packed
