import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_208 : checkRange .r200 208 1 = true := by decide +kernel
theorem bin_200_209 : checkRange .r200 209 1 = true := by decide +kernel
theorem bin_200_210 : checkRange .r200 210 1 = true := by decide +kernel
theorem bin_200_211 : checkRange .r200 211 1 = true := by decide +kernel
theorem bin_200_212 : checkRange .r200 212 1 = true := by decide +kernel
theorem bin_200_213 : checkRange .r200 213 1 = true := by decide +kernel
theorem bin_200_214 : checkRange .r200 214 1 = true := by decide +kernel
theorem bin_200_215 : checkRange .r200 215 1 = true := by decide +kernel
theorem bin_200_216 : checkRange .r200 216 1 = true := by decide +kernel
theorem bin_200_217 : checkRange .r200 217 1 = true := by decide +kernel
theorem bin_200_218 : checkRange .r200 218 1 = true := by decide +kernel
theorem bin_200_219 : checkRange .r200 219 1 = true := by decide +kernel
theorem bin_200_220 : checkRange .r200 220 1 = true := by decide +kernel
theorem bin_200_221 : checkRange .r200 221 1 = true := by decide +kernel
theorem bin_200_222 : checkRange .r200 222 1 = true := by decide +kernel
theorem bin_200_223 : checkRange .r200 223 1 = true := by decide +kernel

theorem range_200_208 : Certified .r200 208 16 :=
  join (join (join (join (certify bin_200_208) (certify bin_200_209)) (join (certify bin_200_210) (certify bin_200_211))) (join (join (certify bin_200_212) (certify bin_200_213)) (join (certify bin_200_214) (certify bin_200_215)))) (join (join (join (certify bin_200_216) (certify bin_200_217)) (join (certify bin_200_218) (certify bin_200_219))) (join (join (certify bin_200_220) (certify bin_200_221)) (join (certify bin_200_222) (certify bin_200_223))))

end GlobalOptimality.MovingArc.PackedTicks
