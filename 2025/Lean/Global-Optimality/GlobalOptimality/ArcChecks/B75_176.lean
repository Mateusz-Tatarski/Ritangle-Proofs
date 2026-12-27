import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_176 : checkRange .r75 176 1 = true := by decide +kernel
theorem bin_75_177 : checkRange .r75 177 1 = true := by decide +kernel
theorem bin_75_178 : checkRange .r75 178 1 = true := by decide +kernel
theorem bin_75_179 : checkRange .r75 179 1 = true := by decide +kernel
theorem bin_75_180 : checkRange .r75 180 1 = true := by decide +kernel
theorem bin_75_181 : checkRange .r75 181 1 = true := by decide +kernel
theorem bin_75_182 : checkRange .r75 182 1 = true := by decide +kernel
theorem bin_75_183 : checkRange .r75 183 1 = true := by decide +kernel
theorem bin_75_184 : checkRange .r75 184 1 = true := by decide +kernel
theorem bin_75_185 : checkRange .r75 185 1 = true := by decide +kernel
theorem bin_75_186 : checkRange .r75 186 1 = true := by decide +kernel
theorem bin_75_187 : checkRange .r75 187 1 = true := by decide +kernel
theorem bin_75_188 : checkRange .r75 188 1 = true := by decide +kernel
theorem bin_75_189 : checkRange .r75 189 1 = true := by decide +kernel
theorem bin_75_190 : checkRange .r75 190 1 = true := by decide +kernel
theorem bin_75_191 : checkRange .r75 191 1 = true := by decide +kernel

theorem range_75_176 : Certified .r75 176 16 :=
  join (join (join (join (certify bin_75_176) (certify bin_75_177)) (join (certify bin_75_178) (certify bin_75_179))) (join (join (certify bin_75_180) (certify bin_75_181)) (join (certify bin_75_182) (certify bin_75_183)))) (join (join (join (certify bin_75_184) (certify bin_75_185)) (join (certify bin_75_186) (certify bin_75_187))) (join (join (certify bin_75_188) (certify bin_75_189)) (join (certify bin_75_190) (certify bin_75_191))))

end GlobalOptimality.MovingArc.PackedTicks
