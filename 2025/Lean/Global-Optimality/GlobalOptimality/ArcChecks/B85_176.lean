import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_176 : checkRange .r85 176 1 = true := by decide +kernel
theorem bin_85_177 : checkRange .r85 177 1 = true := by decide +kernel
theorem bin_85_178 : checkRange .r85 178 1 = true := by decide +kernel
theorem bin_85_179 : checkRange .r85 179 1 = true := by decide +kernel
theorem bin_85_180 : checkRange .r85 180 1 = true := by decide +kernel
theorem bin_85_181 : checkRange .r85 181 1 = true := by decide +kernel
theorem bin_85_182 : checkRange .r85 182 1 = true := by decide +kernel
theorem bin_85_183 : checkRange .r85 183 1 = true := by decide +kernel
theorem bin_85_184 : checkRange .r85 184 1 = true := by decide +kernel
theorem bin_85_185 : checkRange .r85 185 1 = true := by decide +kernel
theorem bin_85_186 : checkRange .r85 186 1 = true := by decide +kernel
theorem bin_85_187 : checkRange .r85 187 1 = true := by decide +kernel
theorem bin_85_188 : checkRange .r85 188 1 = true := by decide +kernel
theorem bin_85_189 : checkRange .r85 189 1 = true := by decide +kernel
theorem bin_85_190 : checkRange .r85 190 1 = true := by decide +kernel
theorem bin_85_191 : checkRange .r85 191 1 = true := by decide +kernel

theorem range_85_176 : Certified .r85 176 16 :=
  join (join (join (join (certify bin_85_176) (certify bin_85_177)) (join (certify bin_85_178) (certify bin_85_179))) (join (join (certify bin_85_180) (certify bin_85_181)) (join (certify bin_85_182) (certify bin_85_183)))) (join (join (join (certify bin_85_184) (certify bin_85_185)) (join (certify bin_85_186) (certify bin_85_187))) (join (join (certify bin_85_188) (certify bin_85_189)) (join (certify bin_85_190) (certify bin_85_191))))

end GlobalOptimality.MovingArc.PackedTicks
