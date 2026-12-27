import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_208 : checkRange .r110 208 1 = true := by decide +kernel
theorem bin_110_209 : checkRange .r110 209 1 = true := by decide +kernel
theorem bin_110_210 : checkRange .r110 210 1 = true := by decide +kernel
theorem bin_110_211 : checkRange .r110 211 1 = true := by decide +kernel
theorem bin_110_212 : checkRange .r110 212 1 = true := by decide +kernel
theorem bin_110_213 : checkRange .r110 213 1 = true := by decide +kernel
theorem bin_110_214 : checkRange .r110 214 1 = true := by decide +kernel
theorem bin_110_215 : checkRange .r110 215 1 = true := by decide +kernel
theorem bin_110_216 : checkRange .r110 216 1 = true := by decide +kernel
theorem bin_110_217 : checkRange .r110 217 1 = true := by decide +kernel
theorem bin_110_218 : checkRange .r110 218 1 = true := by decide +kernel
theorem bin_110_219 : checkRange .r110 219 1 = true := by decide +kernel
theorem bin_110_220 : checkRange .r110 220 1 = true := by decide +kernel
theorem bin_110_221 : checkRange .r110 221 1 = true := by decide +kernel
theorem bin_110_222 : checkRange .r110 222 1 = true := by decide +kernel
theorem bin_110_223 : checkRange .r110 223 1 = true := by decide +kernel

theorem range_110_208 : Certified .r110 208 16 :=
  join (join (join (join (certify bin_110_208) (certify bin_110_209)) (join (certify bin_110_210) (certify bin_110_211))) (join (join (certify bin_110_212) (certify bin_110_213)) (join (certify bin_110_214) (certify bin_110_215)))) (join (join (join (certify bin_110_216) (certify bin_110_217)) (join (certify bin_110_218) (certify bin_110_219))) (join (join (certify bin_110_220) (certify bin_110_221)) (join (certify bin_110_222) (certify bin_110_223))))

end GlobalOptimality.MovingArc.PackedTicks
