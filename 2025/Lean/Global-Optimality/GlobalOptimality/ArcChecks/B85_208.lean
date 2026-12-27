import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_208 : checkRange .r85 208 1 = true := by decide +kernel
theorem bin_85_209 : checkRange .r85 209 1 = true := by decide +kernel
theorem bin_85_210 : checkRange .r85 210 1 = true := by decide +kernel
theorem bin_85_211 : checkRange .r85 211 1 = true := by decide +kernel
theorem bin_85_212 : checkRange .r85 212 1 = true := by decide +kernel
theorem bin_85_213 : checkRange .r85 213 1 = true := by decide +kernel
theorem bin_85_214 : checkRange .r85 214 1 = true := by decide +kernel
theorem bin_85_215 : checkRange .r85 215 1 = true := by decide +kernel
theorem bin_85_216 : checkRange .r85 216 1 = true := by decide +kernel
theorem bin_85_217 : checkRange .r85 217 1 = true := by decide +kernel
theorem bin_85_218 : checkRange .r85 218 1 = true := by decide +kernel
theorem bin_85_219 : checkRange .r85 219 1 = true := by decide +kernel
theorem bin_85_220 : checkRange .r85 220 1 = true := by decide +kernel
theorem bin_85_221 : checkRange .r85 221 1 = true := by decide +kernel
theorem bin_85_222 : checkRange .r85 222 1 = true := by decide +kernel
theorem bin_85_223 : checkRange .r85 223 1 = true := by decide +kernel

theorem range_85_208 : Certified .r85 208 16 :=
  join (join (join (join (certify bin_85_208) (certify bin_85_209)) (join (certify bin_85_210) (certify bin_85_211))) (join (join (certify bin_85_212) (certify bin_85_213)) (join (certify bin_85_214) (certify bin_85_215)))) (join (join (join (certify bin_85_216) (certify bin_85_217)) (join (certify bin_85_218) (certify bin_85_219))) (join (join (certify bin_85_220) (certify bin_85_221)) (join (certify bin_85_222) (certify bin_85_223))))

end GlobalOptimality.MovingArc.PackedTicks
