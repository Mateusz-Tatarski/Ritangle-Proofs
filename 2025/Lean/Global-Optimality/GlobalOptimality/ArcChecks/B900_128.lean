import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_128 : checkRange .r900 128 1 = true := by decide +kernel
theorem bin_900_129 : checkRange .r900 129 1 = true := by decide +kernel
theorem bin_900_130 : checkRange .r900 130 1 = true := by decide +kernel
theorem bin_900_131 : checkRange .r900 131 1 = true := by decide +kernel
theorem bin_900_132 : checkRange .r900 132 1 = true := by decide +kernel
theorem bin_900_133 : checkRange .r900 133 1 = true := by decide +kernel
theorem bin_900_134 : checkRange .r900 134 1 = true := by decide +kernel
theorem bin_900_135 : checkRange .r900 135 1 = true := by decide +kernel
theorem bin_900_136 : checkRange .r900 136 1 = true := by decide +kernel
theorem bin_900_137 : checkRange .r900 137 1 = true := by decide +kernel
theorem bin_900_138 : checkRange .r900 138 1 = true := by decide +kernel
theorem bin_900_139 : checkRange .r900 139 1 = true := by decide +kernel
theorem bin_900_140 : checkRange .r900 140 1 = true := by decide +kernel
theorem bin_900_141 : checkRange .r900 141 1 = true := by decide +kernel
theorem bin_900_142 : checkRange .r900 142 1 = true := by decide +kernel
theorem bin_900_143 : checkRange .r900 143 1 = true := by decide +kernel

theorem range_900_128 : Certified .r900 128 16 :=
  join (join (join (join (certify bin_900_128) (certify bin_900_129)) (join (certify bin_900_130) (certify bin_900_131))) (join (join (certify bin_900_132) (certify bin_900_133)) (join (certify bin_900_134) (certify bin_900_135)))) (join (join (join (certify bin_900_136) (certify bin_900_137)) (join (certify bin_900_138) (certify bin_900_139))) (join (join (certify bin_900_140) (certify bin_900_141)) (join (certify bin_900_142) (certify bin_900_143))))

end GlobalOptimality.MovingArc.PackedTicks
