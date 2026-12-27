import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_144 : checkRange .r150 144 1 = true := by decide +kernel
theorem bin_150_145 : checkRange .r150 145 1 = true := by decide +kernel
theorem bin_150_146 : checkRange .r150 146 1 = true := by decide +kernel
theorem bin_150_147 : checkRange .r150 147 1 = true := by decide +kernel
theorem bin_150_148 : checkRange .r150 148 1 = true := by decide +kernel
theorem bin_150_149 : checkRange .r150 149 1 = true := by decide +kernel
theorem bin_150_150 : checkRange .r150 150 1 = true := by decide +kernel
theorem bin_150_151 : checkRange .r150 151 1 = true := by decide +kernel
theorem bin_150_152 : checkRange .r150 152 1 = true := by decide +kernel
theorem bin_150_153 : checkRange .r150 153 1 = true := by decide +kernel
theorem bin_150_154 : checkRange .r150 154 1 = true := by decide +kernel
theorem bin_150_155 : checkRange .r150 155 1 = true := by decide +kernel
theorem bin_150_156 : checkRange .r150 156 1 = true := by decide +kernel
theorem bin_150_157 : checkRange .r150 157 1 = true := by decide +kernel
theorem bin_150_158 : checkRange .r150 158 1 = true := by decide +kernel
theorem bin_150_159 : checkRange .r150 159 1 = true := by decide +kernel

theorem range_150_144 : Certified .r150 144 16 :=
  join (join (join (join (certify bin_150_144) (certify bin_150_145)) (join (certify bin_150_146) (certify bin_150_147))) (join (join (certify bin_150_148) (certify bin_150_149)) (join (certify bin_150_150) (certify bin_150_151)))) (join (join (join (certify bin_150_152) (certify bin_150_153)) (join (certify bin_150_154) (certify bin_150_155))) (join (join (certify bin_150_156) (certify bin_150_157)) (join (certify bin_150_158) (certify bin_150_159))))

end GlobalOptimality.MovingArc.PackedTicks
