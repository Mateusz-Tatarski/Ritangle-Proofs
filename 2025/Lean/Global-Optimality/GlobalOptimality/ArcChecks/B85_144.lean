import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_144 : checkRange .r85 144 1 = true := by decide +kernel
theorem bin_85_145 : checkRange .r85 145 1 = true := by decide +kernel
theorem bin_85_146 : checkRange .r85 146 1 = true := by decide +kernel
theorem bin_85_147 : checkRange .r85 147 1 = true := by decide +kernel
theorem bin_85_148 : checkRange .r85 148 1 = true := by decide +kernel
theorem bin_85_149 : checkRange .r85 149 1 = true := by decide +kernel
theorem bin_85_150 : checkRange .r85 150 1 = true := by decide +kernel
theorem bin_85_151 : checkRange .r85 151 1 = true := by decide +kernel
theorem bin_85_152 : checkRange .r85 152 1 = true := by decide +kernel
theorem bin_85_153 : checkRange .r85 153 1 = true := by decide +kernel
theorem bin_85_154 : checkRange .r85 154 1 = true := by decide +kernel
theorem bin_85_155 : checkRange .r85 155 1 = true := by decide +kernel
theorem bin_85_156 : checkRange .r85 156 1 = true := by decide +kernel
theorem bin_85_157 : checkRange .r85 157 1 = true := by decide +kernel
theorem bin_85_158 : checkRange .r85 158 1 = true := by decide +kernel
theorem bin_85_159 : checkRange .r85 159 1 = true := by decide +kernel

theorem range_85_144 : Certified .r85 144 16 :=
  join (join (join (join (certify bin_85_144) (certify bin_85_145)) (join (certify bin_85_146) (certify bin_85_147))) (join (join (certify bin_85_148) (certify bin_85_149)) (join (certify bin_85_150) (certify bin_85_151)))) (join (join (join (certify bin_85_152) (certify bin_85_153)) (join (certify bin_85_154) (certify bin_85_155))) (join (join (certify bin_85_156) (certify bin_85_157)) (join (certify bin_85_158) (certify bin_85_159))))

end GlobalOptimality.MovingArc.PackedTicks
