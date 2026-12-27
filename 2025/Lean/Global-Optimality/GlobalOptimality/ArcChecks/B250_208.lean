import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_208 : checkRange .r250 208 1 = true := by decide +kernel
theorem bin_250_209 : checkRange .r250 209 1 = true := by decide +kernel
theorem bin_250_210 : checkRange .r250 210 1 = true := by decide +kernel
theorem bin_250_211 : checkRange .r250 211 1 = true := by decide +kernel
theorem bin_250_212 : checkRange .r250 212 1 = true := by decide +kernel
theorem bin_250_213 : checkRange .r250 213 1 = true := by decide +kernel
theorem bin_250_214 : checkRange .r250 214 1 = true := by decide +kernel
theorem bin_250_215 : checkRange .r250 215 1 = true := by decide +kernel
theorem bin_250_216 : checkRange .r250 216 1 = true := by decide +kernel
theorem bin_250_217 : checkRange .r250 217 1 = true := by decide +kernel
theorem bin_250_218 : checkRange .r250 218 1 = true := by decide +kernel
theorem bin_250_219 : checkRange .r250 219 1 = true := by decide +kernel
theorem bin_250_220 : checkRange .r250 220 1 = true := by decide +kernel
theorem bin_250_221 : checkRange .r250 221 1 = true := by decide +kernel
theorem bin_250_222 : checkRange .r250 222 1 = true := by decide +kernel
theorem bin_250_223 : checkRange .r250 223 1 = true := by decide +kernel

theorem range_250_208 : Certified .r250 208 16 :=
  join (join (join (join (certify bin_250_208) (certify bin_250_209)) (join (certify bin_250_210) (certify bin_250_211))) (join (join (certify bin_250_212) (certify bin_250_213)) (join (certify bin_250_214) (certify bin_250_215)))) (join (join (join (certify bin_250_216) (certify bin_250_217)) (join (certify bin_250_218) (certify bin_250_219))) (join (join (certify bin_250_220) (certify bin_250_221)) (join (certify bin_250_222) (certify bin_250_223))))

end GlobalOptimality.MovingArc.PackedTicks
