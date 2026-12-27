import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_144 : checkRange .r250 144 1 = true := by decide +kernel
theorem bin_250_145 : checkRange .r250 145 1 = true := by decide +kernel
theorem bin_250_146 : checkRange .r250 146 1 = true := by decide +kernel
theorem bin_250_147 : checkRange .r250 147 1 = true := by decide +kernel
theorem bin_250_148 : checkRange .r250 148 1 = true := by decide +kernel
theorem bin_250_149 : checkRange .r250 149 1 = true := by decide +kernel
theorem bin_250_150 : checkRange .r250 150 1 = true := by decide +kernel
theorem bin_250_151 : checkRange .r250 151 1 = true := by decide +kernel
theorem bin_250_152 : checkRange .r250 152 1 = true := by decide +kernel
theorem bin_250_153 : checkRange .r250 153 1 = true := by decide +kernel
theorem bin_250_154 : checkRange .r250 154 1 = true := by decide +kernel
theorem bin_250_155 : checkRange .r250 155 1 = true := by decide +kernel
theorem bin_250_156 : checkRange .r250 156 1 = true := by decide +kernel
theorem bin_250_157 : checkRange .r250 157 1 = true := by decide +kernel
theorem bin_250_158 : checkRange .r250 158 1 = true := by decide +kernel
theorem bin_250_159 : checkRange .r250 159 1 = true := by decide +kernel

theorem range_250_144 : Certified .r250 144 16 :=
  join (join (join (join (certify bin_250_144) (certify bin_250_145)) (join (certify bin_250_146) (certify bin_250_147))) (join (join (certify bin_250_148) (certify bin_250_149)) (join (certify bin_250_150) (certify bin_250_151)))) (join (join (join (certify bin_250_152) (certify bin_250_153)) (join (certify bin_250_154) (certify bin_250_155))) (join (join (certify bin_250_156) (certify bin_250_157)) (join (certify bin_250_158) (certify bin_250_159))))

end GlobalOptimality.MovingArc.PackedTicks
