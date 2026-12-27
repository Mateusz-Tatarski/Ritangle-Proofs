import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_176 : checkRange .r250 176 1 = true := by decide +kernel
theorem bin_250_177 : checkRange .r250 177 1 = true := by decide +kernel
theorem bin_250_178 : checkRange .r250 178 1 = true := by decide +kernel
theorem bin_250_179 : checkRange .r250 179 1 = true := by decide +kernel
theorem bin_250_180 : checkRange .r250 180 1 = true := by decide +kernel
theorem bin_250_181 : checkRange .r250 181 1 = true := by decide +kernel
theorem bin_250_182 : checkRange .r250 182 1 = true := by decide +kernel
theorem bin_250_183 : checkRange .r250 183 1 = true := by decide +kernel
theorem bin_250_184 : checkRange .r250 184 1 = true := by decide +kernel
theorem bin_250_185 : checkRange .r250 185 1 = true := by decide +kernel
theorem bin_250_186 : checkRange .r250 186 1 = true := by decide +kernel
theorem bin_250_187 : checkRange .r250 187 1 = true := by decide +kernel
theorem bin_250_188 : checkRange .r250 188 1 = true := by decide +kernel
theorem bin_250_189 : checkRange .r250 189 1 = true := by decide +kernel
theorem bin_250_190 : checkRange .r250 190 1 = true := by decide +kernel
theorem bin_250_191 : checkRange .r250 191 1 = true := by decide +kernel

theorem range_250_176 : Certified .r250 176 16 :=
  join (join (join (join (certify bin_250_176) (certify bin_250_177)) (join (certify bin_250_178) (certify bin_250_179))) (join (join (certify bin_250_180) (certify bin_250_181)) (join (certify bin_250_182) (certify bin_250_183)))) (join (join (join (certify bin_250_184) (certify bin_250_185)) (join (certify bin_250_186) (certify bin_250_187))) (join (join (certify bin_250_188) (certify bin_250_189)) (join (certify bin_250_190) (certify bin_250_191))))

end GlobalOptimality.MovingArc.PackedTicks
