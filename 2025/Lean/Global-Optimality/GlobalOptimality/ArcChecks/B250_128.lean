import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_128 : checkRange .r250 128 1 = true := by decide +kernel
theorem bin_250_129 : checkRange .r250 129 1 = true := by decide +kernel
theorem bin_250_130 : checkRange .r250 130 1 = true := by decide +kernel
theorem bin_250_131 : checkRange .r250 131 1 = true := by decide +kernel
theorem bin_250_132 : checkRange .r250 132 1 = true := by decide +kernel
theorem bin_250_133 : checkRange .r250 133 1 = true := by decide +kernel
theorem bin_250_134 : checkRange .r250 134 1 = true := by decide +kernel
theorem bin_250_135 : checkRange .r250 135 1 = true := by decide +kernel
theorem bin_250_136 : checkRange .r250 136 1 = true := by decide +kernel
theorem bin_250_137 : checkRange .r250 137 1 = true := by decide +kernel
theorem bin_250_138 : checkRange .r250 138 1 = true := by decide +kernel
theorem bin_250_139 : checkRange .r250 139 1 = true := by decide +kernel
theorem bin_250_140 : checkRange .r250 140 1 = true := by decide +kernel
theorem bin_250_141 : checkRange .r250 141 1 = true := by decide +kernel
theorem bin_250_142 : checkRange .r250 142 1 = true := by decide +kernel
theorem bin_250_143 : checkRange .r250 143 1 = true := by decide +kernel

theorem range_250_128 : Certified .r250 128 16 :=
  join (join (join (join (certify bin_250_128) (certify bin_250_129)) (join (certify bin_250_130) (certify bin_250_131))) (join (join (certify bin_250_132) (certify bin_250_133)) (join (certify bin_250_134) (certify bin_250_135)))) (join (join (join (certify bin_250_136) (certify bin_250_137)) (join (certify bin_250_138) (certify bin_250_139))) (join (join (certify bin_250_140) (certify bin_250_141)) (join (certify bin_250_142) (certify bin_250_143))))

end GlobalOptimality.MovingArc.PackedTicks
