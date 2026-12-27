import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_144 : checkRange .r200 144 1 = true := by decide +kernel
theorem bin_200_145 : checkRange .r200 145 1 = true := by decide +kernel
theorem bin_200_146 : checkRange .r200 146 1 = true := by decide +kernel
theorem bin_200_147 : checkRange .r200 147 1 = true := by decide +kernel
theorem bin_200_148 : checkRange .r200 148 1 = true := by decide +kernel
theorem bin_200_149 : checkRange .r200 149 1 = true := by decide +kernel
theorem bin_200_150 : checkRange .r200 150 1 = true := by decide +kernel
theorem bin_200_151 : checkRange .r200 151 1 = true := by decide +kernel
theorem bin_200_152 : checkRange .r200 152 1 = true := by decide +kernel
theorem bin_200_153 : checkRange .r200 153 1 = true := by decide +kernel
theorem bin_200_154 : checkRange .r200 154 1 = true := by decide +kernel
theorem bin_200_155 : checkRange .r200 155 1 = true := by decide +kernel
theorem bin_200_156 : checkRange .r200 156 1 = true := by decide +kernel
theorem bin_200_157 : checkRange .r200 157 1 = true := by decide +kernel
theorem bin_200_158 : checkRange .r200 158 1 = true := by decide +kernel
theorem bin_200_159 : checkRange .r200 159 1 = true := by decide +kernel

theorem range_200_144 : Certified .r200 144 16 :=
  join (join (join (join (certify bin_200_144) (certify bin_200_145)) (join (certify bin_200_146) (certify bin_200_147))) (join (join (certify bin_200_148) (certify bin_200_149)) (join (certify bin_200_150) (certify bin_200_151)))) (join (join (join (certify bin_200_152) (certify bin_200_153)) (join (certify bin_200_154) (certify bin_200_155))) (join (join (certify bin_200_156) (certify bin_200_157)) (join (certify bin_200_158) (certify bin_200_159))))

end GlobalOptimality.MovingArc.PackedTicks
