import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_176 : checkRange .r900 176 1 = true := by decide +kernel
theorem bin_900_177 : checkRange .r900 177 1 = true := by decide +kernel
theorem bin_900_178 : checkRange .r900 178 1 = true := by decide +kernel
theorem bin_900_179 : checkRange .r900 179 1 = true := by decide +kernel
theorem bin_900_180 : checkRange .r900 180 1 = true := by decide +kernel
theorem bin_900_181 : checkRange .r900 181 1 = true := by decide +kernel
theorem bin_900_182 : checkRange .r900 182 1 = true := by decide +kernel
theorem bin_900_183 : checkRange .r900 183 1 = true := by decide +kernel
theorem bin_900_184 : checkRange .r900 184 1 = true := by decide +kernel
theorem bin_900_185 : checkRange .r900 185 1 = true := by decide +kernel
theorem bin_900_186 : checkRange .r900 186 1 = true := by decide +kernel
theorem bin_900_187 : checkRange .r900 187 1 = true := by decide +kernel
theorem bin_900_188 : checkRange .r900 188 1 = true := by decide +kernel
theorem bin_900_189 : checkRange .r900 189 1 = true := by decide +kernel
theorem bin_900_190 : checkRange .r900 190 1 = true := by decide +kernel
theorem bin_900_191 : checkRange .r900 191 1 = true := by decide +kernel

theorem range_900_176 : Certified .r900 176 16 :=
  join (join (join (join (certify bin_900_176) (certify bin_900_177)) (join (certify bin_900_178) (certify bin_900_179))) (join (join (certify bin_900_180) (certify bin_900_181)) (join (certify bin_900_182) (certify bin_900_183)))) (join (join (join (certify bin_900_184) (certify bin_900_185)) (join (certify bin_900_186) (certify bin_900_187))) (join (join (certify bin_900_188) (certify bin_900_189)) (join (certify bin_900_190) (certify bin_900_191))))

end GlobalOptimality.MovingArc.PackedTicks
