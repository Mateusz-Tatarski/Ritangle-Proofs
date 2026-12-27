import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_208 : checkRange .r900 208 1 = true := by decide +kernel
theorem bin_900_209 : checkRange .r900 209 1 = true := by decide +kernel
theorem bin_900_210 : checkRange .r900 210 1 = true := by decide +kernel
theorem bin_900_211 : checkRange .r900 211 1 = true := by decide +kernel
theorem bin_900_212 : checkRange .r900 212 1 = true := by decide +kernel
theorem bin_900_213 : checkRange .r900 213 1 = true := by decide +kernel
theorem bin_900_214 : checkRange .r900 214 1 = true := by decide +kernel
theorem bin_900_215 : checkRange .r900 215 1 = true := by decide +kernel
theorem bin_900_216 : checkRange .r900 216 1 = true := by decide +kernel
theorem bin_900_217 : checkRange .r900 217 1 = true := by decide +kernel
theorem bin_900_218 : checkRange .r900 218 1 = true := by decide +kernel
theorem bin_900_219 : checkRange .r900 219 1 = true := by decide +kernel
theorem bin_900_220 : checkRange .r900 220 1 = true := by decide +kernel
theorem bin_900_221 : checkRange .r900 221 1 = true := by decide +kernel
theorem bin_900_222 : checkRange .r900 222 1 = true := by decide +kernel
theorem bin_900_223 : checkRange .r900 223 1 = true := by decide +kernel

theorem range_900_208 : Certified .r900 208 16 :=
  join (join (join (join (certify bin_900_208) (certify bin_900_209)) (join (certify bin_900_210) (certify bin_900_211))) (join (join (certify bin_900_212) (certify bin_900_213)) (join (certify bin_900_214) (certify bin_900_215)))) (join (join (join (certify bin_900_216) (certify bin_900_217)) (join (certify bin_900_218) (certify bin_900_219))) (join (join (certify bin_900_220) (certify bin_900_221)) (join (certify bin_900_222) (certify bin_900_223))))

end GlobalOptimality.MovingArc.PackedTicks
