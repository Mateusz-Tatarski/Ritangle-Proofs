import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_144 : checkRange .r75 144 1 = true := by decide +kernel
theorem bin_75_145 : checkRange .r75 145 1 = true := by decide +kernel
theorem bin_75_146 : checkRange .r75 146 1 = true := by decide +kernel
theorem bin_75_147 : checkRange .r75 147 1 = true := by decide +kernel
theorem bin_75_148 : checkRange .r75 148 1 = true := by decide +kernel
theorem bin_75_149 : checkRange .r75 149 1 = true := by decide +kernel
theorem bin_75_150 : checkRange .r75 150 1 = true := by decide +kernel
theorem bin_75_151 : checkRange .r75 151 1 = true := by decide +kernel
theorem bin_75_152 : checkRange .r75 152 1 = true := by decide +kernel
theorem bin_75_153 : checkRange .r75 153 1 = true := by decide +kernel
theorem bin_75_154 : checkRange .r75 154 1 = true := by decide +kernel
theorem bin_75_155 : checkRange .r75 155 1 = true := by decide +kernel
theorem bin_75_156 : checkRange .r75 156 1 = true := by decide +kernel
theorem bin_75_157 : checkRange .r75 157 1 = true := by decide +kernel
theorem bin_75_158 : checkRange .r75 158 1 = true := by decide +kernel
theorem bin_75_159 : checkRange .r75 159 1 = true := by decide +kernel

theorem range_75_144 : Certified .r75 144 16 :=
  join (join (join (join (certify bin_75_144) (certify bin_75_145)) (join (certify bin_75_146) (certify bin_75_147))) (join (join (certify bin_75_148) (certify bin_75_149)) (join (certify bin_75_150) (certify bin_75_151)))) (join (join (join (certify bin_75_152) (certify bin_75_153)) (join (certify bin_75_154) (certify bin_75_155))) (join (join (certify bin_75_156) (certify bin_75_157)) (join (certify bin_75_158) (certify bin_75_159))))

end GlobalOptimality.MovingArc.PackedTicks
