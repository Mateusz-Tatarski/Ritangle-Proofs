import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_176 : checkRange .r110 176 1 = true := by decide +kernel
theorem bin_110_177 : checkRange .r110 177 1 = true := by decide +kernel
theorem bin_110_178 : checkRange .r110 178 1 = true := by decide +kernel
theorem bin_110_179 : checkRange .r110 179 1 = true := by decide +kernel
theorem bin_110_180 : checkRange .r110 180 1 = true := by decide +kernel
theorem bin_110_181 : checkRange .r110 181 1 = true := by decide +kernel
theorem bin_110_182 : checkRange .r110 182 1 = true := by decide +kernel
theorem bin_110_183 : checkRange .r110 183 1 = true := by decide +kernel
theorem bin_110_184 : checkRange .r110 184 1 = true := by decide +kernel
theorem bin_110_185 : checkRange .r110 185 1 = true := by decide +kernel
theorem bin_110_186 : checkRange .r110 186 1 = true := by decide +kernel
theorem bin_110_187 : checkRange .r110 187 1 = true := by decide +kernel
theorem bin_110_188 : checkRange .r110 188 1 = true := by decide +kernel
theorem bin_110_189 : checkRange .r110 189 1 = true := by decide +kernel
theorem bin_110_190 : checkRange .r110 190 1 = true := by decide +kernel
theorem bin_110_191 : checkRange .r110 191 1 = true := by decide +kernel

theorem range_110_176 : Certified .r110 176 16 :=
  join (join (join (join (certify bin_110_176) (certify bin_110_177)) (join (certify bin_110_178) (certify bin_110_179))) (join (join (certify bin_110_180) (certify bin_110_181)) (join (certify bin_110_182) (certify bin_110_183)))) (join (join (join (certify bin_110_184) (certify bin_110_185)) (join (certify bin_110_186) (certify bin_110_187))) (join (join (certify bin_110_188) (certify bin_110_189)) (join (certify bin_110_190) (certify bin_110_191))))

end GlobalOptimality.MovingArc.PackedTicks
