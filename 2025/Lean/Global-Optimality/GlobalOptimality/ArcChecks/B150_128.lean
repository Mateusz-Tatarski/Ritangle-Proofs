import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_128 : checkRange .r150 128 1 = true := by decide +kernel
theorem bin_150_129 : checkRange .r150 129 1 = true := by decide +kernel
theorem bin_150_130 : checkRange .r150 130 1 = true := by decide +kernel
theorem bin_150_131 : checkRange .r150 131 1 = true := by decide +kernel
theorem bin_150_132 : checkRange .r150 132 1 = true := by decide +kernel
theorem bin_150_133 : checkRange .r150 133 1 = true := by decide +kernel
theorem bin_150_134 : checkRange .r150 134 1 = true := by decide +kernel
theorem bin_150_135 : checkRange .r150 135 1 = true := by decide +kernel
theorem bin_150_136 : checkRange .r150 136 1 = true := by decide +kernel
theorem bin_150_137 : checkRange .r150 137 1 = true := by decide +kernel
theorem bin_150_138 : checkRange .r150 138 1 = true := by decide +kernel
theorem bin_150_139 : checkRange .r150 139 1 = true := by decide +kernel
theorem bin_150_140 : checkRange .r150 140 1 = true := by decide +kernel
theorem bin_150_141 : checkRange .r150 141 1 = true := by decide +kernel
theorem bin_150_142 : checkRange .r150 142 1 = true := by decide +kernel
theorem bin_150_143 : checkRange .r150 143 1 = true := by decide +kernel

theorem range_150_128 : Certified .r150 128 16 :=
  join (join (join (join (certify bin_150_128) (certify bin_150_129)) (join (certify bin_150_130) (certify bin_150_131))) (join (join (certify bin_150_132) (certify bin_150_133)) (join (certify bin_150_134) (certify bin_150_135)))) (join (join (join (certify bin_150_136) (certify bin_150_137)) (join (certify bin_150_138) (certify bin_150_139))) (join (join (certify bin_150_140) (certify bin_150_141)) (join (certify bin_150_142) (certify bin_150_143))))

end GlobalOptimality.MovingArc.PackedTicks
