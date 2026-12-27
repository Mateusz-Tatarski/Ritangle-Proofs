import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_176 : checkRange .r200 176 1 = true := by decide +kernel
theorem bin_200_177 : checkRange .r200 177 1 = true := by decide +kernel
theorem bin_200_178 : checkRange .r200 178 1 = true := by decide +kernel
theorem bin_200_179 : checkRange .r200 179 1 = true := by decide +kernel
theorem bin_200_180 : checkRange .r200 180 1 = true := by decide +kernel
theorem bin_200_181 : checkRange .r200 181 1 = true := by decide +kernel
theorem bin_200_182 : checkRange .r200 182 1 = true := by decide +kernel
theorem bin_200_183 : checkRange .r200 183 1 = true := by decide +kernel
theorem bin_200_184 : checkRange .r200 184 1 = true := by decide +kernel
theorem bin_200_185 : checkRange .r200 185 1 = true := by decide +kernel
theorem bin_200_186 : checkRange .r200 186 1 = true := by decide +kernel
theorem bin_200_187 : checkRange .r200 187 1 = true := by decide +kernel
theorem bin_200_188 : checkRange .r200 188 1 = true := by decide +kernel
theorem bin_200_189 : checkRange .r200 189 1 = true := by decide +kernel
theorem bin_200_190 : checkRange .r200 190 1 = true := by decide +kernel
theorem bin_200_191 : checkRange .r200 191 1 = true := by decide +kernel

theorem range_200_176 : Certified .r200 176 16 :=
  join (join (join (join (certify bin_200_176) (certify bin_200_177)) (join (certify bin_200_178) (certify bin_200_179))) (join (join (certify bin_200_180) (certify bin_200_181)) (join (certify bin_200_182) (certify bin_200_183)))) (join (join (join (certify bin_200_184) (certify bin_200_185)) (join (certify bin_200_186) (certify bin_200_187))) (join (join (certify bin_200_188) (certify bin_200_189)) (join (certify bin_200_190) (certify bin_200_191))))

end GlobalOptimality.MovingArc.PackedTicks
