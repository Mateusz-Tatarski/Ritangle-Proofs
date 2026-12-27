import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_128 : checkRange .r200 128 1 = true := by decide +kernel
theorem bin_200_129 : checkRange .r200 129 1 = true := by decide +kernel
theorem bin_200_130 : checkRange .r200 130 1 = true := by decide +kernel
theorem bin_200_131 : checkRange .r200 131 1 = true := by decide +kernel
theorem bin_200_132 : checkRange .r200 132 1 = true := by decide +kernel
theorem bin_200_133 : checkRange .r200 133 1 = true := by decide +kernel
theorem bin_200_134 : checkRange .r200 134 1 = true := by decide +kernel
theorem bin_200_135 : checkRange .r200 135 1 = true := by decide +kernel
theorem bin_200_136 : checkRange .r200 136 1 = true := by decide +kernel
theorem bin_200_137 : checkRange .r200 137 1 = true := by decide +kernel
theorem bin_200_138 : checkRange .r200 138 1 = true := by decide +kernel
theorem bin_200_139 : checkRange .r200 139 1 = true := by decide +kernel
theorem bin_200_140 : checkRange .r200 140 1 = true := by decide +kernel
theorem bin_200_141 : checkRange .r200 141 1 = true := by decide +kernel
theorem bin_200_142 : checkRange .r200 142 1 = true := by decide +kernel
theorem bin_200_143 : checkRange .r200 143 1 = true := by decide +kernel

theorem range_200_128 : Certified .r200 128 16 :=
  join (join (join (join (certify bin_200_128) (certify bin_200_129)) (join (certify bin_200_130) (certify bin_200_131))) (join (join (certify bin_200_132) (certify bin_200_133)) (join (certify bin_200_134) (certify bin_200_135)))) (join (join (join (certify bin_200_136) (certify bin_200_137)) (join (certify bin_200_138) (certify bin_200_139))) (join (join (certify bin_200_140) (certify bin_200_141)) (join (certify bin_200_142) (certify bin_200_143))))

end GlobalOptimality.MovingArc.PackedTicks
