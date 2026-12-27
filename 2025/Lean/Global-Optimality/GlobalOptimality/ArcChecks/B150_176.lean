import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_176 : checkRange .r150 176 1 = true := by decide +kernel
theorem bin_150_177 : checkRange .r150 177 1 = true := by decide +kernel
theorem bin_150_178 : checkRange .r150 178 1 = true := by decide +kernel
theorem bin_150_179 : checkRange .r150 179 1 = true := by decide +kernel
theorem bin_150_180 : checkRange .r150 180 1 = true := by decide +kernel
theorem bin_150_181 : checkRange .r150 181 1 = true := by decide +kernel
theorem bin_150_182 : checkRange .r150 182 1 = true := by decide +kernel
theorem bin_150_183 : checkRange .r150 183 1 = true := by decide +kernel
theorem bin_150_184 : checkRange .r150 184 1 = true := by decide +kernel
theorem bin_150_185 : checkRange .r150 185 1 = true := by decide +kernel
theorem bin_150_186 : checkRange .r150 186 1 = true := by decide +kernel
theorem bin_150_187 : checkRange .r150 187 1 = true := by decide +kernel
theorem bin_150_188 : checkRange .r150 188 1 = true := by decide +kernel
theorem bin_150_189 : checkRange .r150 189 1 = true := by decide +kernel
theorem bin_150_190 : checkRange .r150 190 1 = true := by decide +kernel
theorem bin_150_191 : checkRange .r150 191 1 = true := by decide +kernel

theorem range_150_176 : Certified .r150 176 16 :=
  join (join (join (join (certify bin_150_176) (certify bin_150_177)) (join (certify bin_150_178) (certify bin_150_179))) (join (join (certify bin_150_180) (certify bin_150_181)) (join (certify bin_150_182) (certify bin_150_183)))) (join (join (join (certify bin_150_184) (certify bin_150_185)) (join (certify bin_150_186) (certify bin_150_187))) (join (join (certify bin_150_188) (certify bin_150_189)) (join (certify bin_150_190) (certify bin_150_191))))

end GlobalOptimality.MovingArc.PackedTicks
