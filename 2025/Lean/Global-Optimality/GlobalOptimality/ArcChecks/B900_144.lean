import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_144 : checkRange .r900 144 1 = true := by decide +kernel
theorem bin_900_145 : checkRange .r900 145 1 = true := by decide +kernel
theorem bin_900_146 : checkRange .r900 146 1 = true := by decide +kernel
theorem bin_900_147 : checkRange .r900 147 1 = true := by decide +kernel
theorem bin_900_148 : checkRange .r900 148 1 = true := by decide +kernel
theorem bin_900_149 : checkRange .r900 149 1 = true := by decide +kernel
theorem bin_900_150 : checkRange .r900 150 1 = true := by decide +kernel
theorem bin_900_151 : checkRange .r900 151 1 = true := by decide +kernel
theorem bin_900_152 : checkRange .r900 152 1 = true := by decide +kernel
theorem bin_900_153 : checkRange .r900 153 1 = true := by decide +kernel
theorem bin_900_154 : checkRange .r900 154 1 = true := by decide +kernel
theorem bin_900_155 : checkRange .r900 155 1 = true := by decide +kernel
theorem bin_900_156 : checkRange .r900 156 1 = true := by decide +kernel
theorem bin_900_157 : checkRange .r900 157 1 = true := by decide +kernel
theorem bin_900_158 : checkRange .r900 158 1 = true := by decide +kernel
theorem bin_900_159 : checkRange .r900 159 1 = true := by decide +kernel

theorem range_900_144 : Certified .r900 144 16 :=
  join (join (join (join (certify bin_900_144) (certify bin_900_145)) (join (certify bin_900_146) (certify bin_900_147))) (join (join (certify bin_900_148) (certify bin_900_149)) (join (certify bin_900_150) (certify bin_900_151)))) (join (join (join (certify bin_900_152) (certify bin_900_153)) (join (certify bin_900_154) (certify bin_900_155))) (join (join (certify bin_900_156) (certify bin_900_157)) (join (certify bin_900_158) (certify bin_900_159))))

end GlobalOptimality.MovingArc.PackedTicks
