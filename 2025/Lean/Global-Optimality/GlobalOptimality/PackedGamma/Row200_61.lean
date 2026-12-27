import GlobalOptimality.PackedArithmetic

namespace GlobalOptimality.MeshCount.Packed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem rows_200_61 : treeRows 128 300 4096 40 160000 200001 100000 12573808000 78558 61 1 = true := by
  decide +kernel

end GlobalOptimality.MeshCount.Packed
