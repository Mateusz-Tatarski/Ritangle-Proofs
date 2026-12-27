import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_208 : checkRange .r75 208 1 = true := by decide +kernel
theorem bin_75_209 : checkRange .r75 209 1 = true := by decide +kernel
theorem bin_75_210 : checkRange .r75 210 1 = true := by decide +kernel
theorem bin_75_211 : checkRange .r75 211 1 = true := by decide +kernel
theorem bin_75_212 : checkRange .r75 212 1 = true := by decide +kernel
theorem bin_75_213 : checkRange .r75 213 1 = true := by decide +kernel
theorem bin_75_214 : checkRange .r75 214 1 = true := by decide +kernel
theorem bin_75_215 : checkRange .r75 215 1 = true := by decide +kernel
theorem bin_75_216 : checkRange .r75 216 1 = true := by decide +kernel
theorem bin_75_217 : checkRange .r75 217 1 = true := by decide +kernel
theorem bin_75_218 : checkRange .r75 218 1 = true := by decide +kernel
theorem bin_75_219 : checkRange .r75 219 1 = true := by decide +kernel
theorem bin_75_220 : checkRange .r75 220 1 = true := by decide +kernel
theorem bin_75_221 : checkRange .r75 221 1 = true := by decide +kernel
theorem bin_75_222 : checkRange .r75 222 1 = true := by decide +kernel
theorem bin_75_223 : checkRange .r75 223 1 = true := by decide +kernel

theorem range_75_208 : Certified .r75 208 16 :=
  join (join (join (join (certify bin_75_208) (certify bin_75_209)) (join (certify bin_75_210) (certify bin_75_211))) (join (join (certify bin_75_212) (certify bin_75_213)) (join (certify bin_75_214) (certify bin_75_215)))) (join (join (join (certify bin_75_216) (certify bin_75_217)) (join (certify bin_75_218) (certify bin_75_219))) (join (join (certify bin_75_220) (certify bin_75_221)) (join (certify bin_75_222) (certify bin_75_223))))

end GlobalOptimality.MovingArc.PackedTicks
