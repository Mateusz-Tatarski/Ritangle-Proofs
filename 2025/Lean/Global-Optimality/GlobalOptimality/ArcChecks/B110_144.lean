import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_144 : checkRange .r110 144 1 = true := by decide +kernel
theorem bin_110_145 : checkRange .r110 145 1 = true := by decide +kernel
theorem bin_110_146 : checkRange .r110 146 1 = true := by decide +kernel
theorem bin_110_147 : checkRange .r110 147 1 = true := by decide +kernel
theorem bin_110_148 : checkRange .r110 148 1 = true := by decide +kernel
theorem bin_110_149 : checkRange .r110 149 1 = true := by decide +kernel
theorem bin_110_150 : checkRange .r110 150 1 = true := by decide +kernel
theorem bin_110_151 : checkRange .r110 151 1 = true := by decide +kernel
theorem bin_110_152 : checkRange .r110 152 1 = true := by decide +kernel
theorem bin_110_153 : checkRange .r110 153 1 = true := by decide +kernel
theorem bin_110_154 : checkRange .r110 154 1 = true := by decide +kernel
theorem bin_110_155 : checkRange .r110 155 1 = true := by decide +kernel
theorem bin_110_156 : checkRange .r110 156 1 = true := by decide +kernel
theorem bin_110_157 : checkRange .r110 157 1 = true := by decide +kernel
theorem bin_110_158 : checkRange .r110 158 1 = true := by decide +kernel
theorem bin_110_159 : checkRange .r110 159 1 = true := by decide +kernel

theorem range_110_144 : Certified .r110 144 16 :=
  join (join (join (join (certify bin_110_144) (certify bin_110_145)) (join (certify bin_110_146) (certify bin_110_147))) (join (join (certify bin_110_148) (certify bin_110_149)) (join (certify bin_110_150) (certify bin_110_151)))) (join (join (join (certify bin_110_152) (certify bin_110_153)) (join (certify bin_110_154) (certify bin_110_155))) (join (join (certify bin_110_156) (certify bin_110_157)) (join (certify bin_110_158) (certify bin_110_159))))

end GlobalOptimality.MovingArc.PackedTicks
