import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_128 : checkRange .r110 128 1 = true := by decide +kernel
theorem bin_110_129 : checkRange .r110 129 1 = true := by decide +kernel
theorem bin_110_130 : checkRange .r110 130 1 = true := by decide +kernel
theorem bin_110_131 : checkRange .r110 131 1 = true := by decide +kernel
theorem bin_110_132 : checkRange .r110 132 1 = true := by decide +kernel
theorem bin_110_133 : checkRange .r110 133 1 = true := by decide +kernel
theorem bin_110_134 : checkRange .r110 134 1 = true := by decide +kernel
theorem bin_110_135 : checkRange .r110 135 1 = true := by decide +kernel
theorem bin_110_136 : checkRange .r110 136 1 = true := by decide +kernel
theorem bin_110_137 : checkRange .r110 137 1 = true := by decide +kernel
theorem bin_110_138 : checkRange .r110 138 1 = true := by decide +kernel
theorem bin_110_139 : checkRange .r110 139 1 = true := by decide +kernel
theorem bin_110_140 : checkRange .r110 140 1 = true := by decide +kernel
theorem bin_110_141 : checkRange .r110 141 1 = true := by decide +kernel
theorem bin_110_142 : checkRange .r110 142 1 = true := by decide +kernel
theorem bin_110_143 : checkRange .r110 143 1 = true := by decide +kernel

theorem range_110_128 : Certified .r110 128 16 :=
  join (join (join (join (certify bin_110_128) (certify bin_110_129)) (join (certify bin_110_130) (certify bin_110_131))) (join (join (certify bin_110_132) (certify bin_110_133)) (join (certify bin_110_134) (certify bin_110_135)))) (join (join (join (certify bin_110_136) (certify bin_110_137)) (join (certify bin_110_138) (certify bin_110_139))) (join (join (certify bin_110_140) (certify bin_110_141)) (join (certify bin_110_142) (certify bin_110_143))))

end GlobalOptimality.MovingArc.PackedTicks
