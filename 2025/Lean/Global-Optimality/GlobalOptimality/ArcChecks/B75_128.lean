import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_128 : checkRange .r75 128 1 = true := by decide +kernel
theorem bin_75_129 : checkRange .r75 129 1 = true := by decide +kernel
theorem bin_75_130 : checkRange .r75 130 1 = true := by decide +kernel
theorem bin_75_131 : checkRange .r75 131 1 = true := by decide +kernel
theorem bin_75_132 : checkRange .r75 132 1 = true := by decide +kernel
theorem bin_75_133 : checkRange .r75 133 1 = true := by decide +kernel
theorem bin_75_134 : checkRange .r75 134 1 = true := by decide +kernel
theorem bin_75_135 : checkRange .r75 135 1 = true := by decide +kernel
theorem bin_75_136 : checkRange .r75 136 1 = true := by decide +kernel
theorem bin_75_137 : checkRange .r75 137 1 = true := by decide +kernel
theorem bin_75_138 : checkRange .r75 138 1 = true := by decide +kernel
theorem bin_75_139 : checkRange .r75 139 1 = true := by decide +kernel
theorem bin_75_140 : checkRange .r75 140 1 = true := by decide +kernel
theorem bin_75_141 : checkRange .r75 141 1 = true := by decide +kernel
theorem bin_75_142 : checkRange .r75 142 1 = true := by decide +kernel
theorem bin_75_143 : checkRange .r75 143 1 = true := by decide +kernel

theorem range_75_128 : Certified .r75 128 16 :=
  join (join (join (join (certify bin_75_128) (certify bin_75_129)) (join (certify bin_75_130) (certify bin_75_131))) (join (join (certify bin_75_132) (certify bin_75_133)) (join (certify bin_75_134) (certify bin_75_135)))) (join (join (join (certify bin_75_136) (certify bin_75_137)) (join (certify bin_75_138) (certify bin_75_139))) (join (join (certify bin_75_140) (certify bin_75_141)) (join (certify bin_75_142) (certify bin_75_143))))

end GlobalOptimality.MovingArc.PackedTicks
