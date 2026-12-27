import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_128 : checkRange .r85 128 1 = true := by decide +kernel
theorem bin_85_129 : checkRange .r85 129 1 = true := by decide +kernel
theorem bin_85_130 : checkRange .r85 130 1 = true := by decide +kernel
theorem bin_85_131 : checkRange .r85 131 1 = true := by decide +kernel
theorem bin_85_132 : checkRange .r85 132 1 = true := by decide +kernel
theorem bin_85_133 : checkRange .r85 133 1 = true := by decide +kernel
theorem bin_85_134 : checkRange .r85 134 1 = true := by decide +kernel
theorem bin_85_135 : checkRange .r85 135 1 = true := by decide +kernel
theorem bin_85_136 : checkRange .r85 136 1 = true := by decide +kernel
theorem bin_85_137 : checkRange .r85 137 1 = true := by decide +kernel
theorem bin_85_138 : checkRange .r85 138 1 = true := by decide +kernel
theorem bin_85_139 : checkRange .r85 139 1 = true := by decide +kernel
theorem bin_85_140 : checkRange .r85 140 1 = true := by decide +kernel
theorem bin_85_141 : checkRange .r85 141 1 = true := by decide +kernel
theorem bin_85_142 : checkRange .r85 142 1 = true := by decide +kernel
theorem bin_85_143 : checkRange .r85 143 1 = true := by decide +kernel

theorem range_85_128 : Certified .r85 128 16 :=
  join (join (join (join (certify bin_85_128) (certify bin_85_129)) (join (certify bin_85_130) (certify bin_85_131))) (join (join (certify bin_85_132) (certify bin_85_133)) (join (certify bin_85_134) (certify bin_85_135)))) (join (join (join (certify bin_85_136) (certify bin_85_137)) (join (certify bin_85_138) (certify bin_85_139))) (join (join (certify bin_85_140) (certify bin_85_141)) (join (certify bin_85_142) (certify bin_85_143))))

end GlobalOptimality.MovingArc.PackedTicks
