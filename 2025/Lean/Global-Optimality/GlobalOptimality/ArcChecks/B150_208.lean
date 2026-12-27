import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_208 : checkRange .r150 208 1 = true := by decide +kernel
theorem bin_150_209 : checkRange .r150 209 1 = true := by decide +kernel
theorem bin_150_210 : checkRange .r150 210 1 = true := by decide +kernel
theorem bin_150_211 : checkRange .r150 211 1 = true := by decide +kernel
theorem bin_150_212 : checkRange .r150 212 1 = true := by decide +kernel
theorem bin_150_213 : checkRange .r150 213 1 = true := by decide +kernel
theorem bin_150_214 : checkRange .r150 214 1 = true := by decide +kernel
theorem bin_150_215 : checkRange .r150 215 1 = true := by decide +kernel
theorem bin_150_216 : checkRange .r150 216 1 = true := by decide +kernel
theorem bin_150_217 : checkRange .r150 217 1 = true := by decide +kernel
theorem bin_150_218 : checkRange .r150 218 1 = true := by decide +kernel
theorem bin_150_219 : checkRange .r150 219 1 = true := by decide +kernel
theorem bin_150_220 : checkRange .r150 220 1 = true := by decide +kernel
theorem bin_150_221 : checkRange .r150 221 1 = true := by decide +kernel
theorem bin_150_222 : checkRange .r150 222 1 = true := by decide +kernel
theorem bin_150_223 : checkRange .r150 223 1 = true := by decide +kernel

theorem range_150_208 : Certified .r150 208 16 :=
  join (join (join (join (certify bin_150_208) (certify bin_150_209)) (join (certify bin_150_210) (certify bin_150_211))) (join (join (certify bin_150_212) (certify bin_150_213)) (join (certify bin_150_214) (certify bin_150_215)))) (join (join (join (certify bin_150_216) (certify bin_150_217)) (join (certify bin_150_218) (certify bin_150_219))) (join (join (certify bin_150_220) (certify bin_150_221)) (join (certify bin_150_222) (certify bin_150_223))))

end GlobalOptimality.MovingArc.PackedTicks
