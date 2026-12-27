import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_224 : checkRange .r75 224 1 = true := by decide +kernel
theorem bin_75_225 : checkRange .r75 225 1 = true := by decide +kernel
theorem bin_75_226 : checkRange .r75 226 1 = true := by decide +kernel
theorem bin_75_227 : checkRange .r75 227 1 = true := by decide +kernel
theorem bin_75_228 : checkRange .r75 228 1 = true := by decide +kernel
theorem bin_75_229 : checkRange .r75 229 1 = true := by decide +kernel
theorem bin_75_230 : checkRange .r75 230 1 = true := by decide +kernel
theorem bin_75_231 : checkRange .r75 231 1 = true := by decide +kernel
theorem bin_75_232 : checkRange .r75 232 1 = true := by decide +kernel
theorem bin_75_233 : checkRange .r75 233 1 = true := by decide +kernel
theorem bin_75_234 : checkRange .r75 234 1 = true := by decide +kernel
theorem bin_75_235 : checkRange .r75 235 1 = true := by decide +kernel
theorem bin_75_236 : checkRange .r75 236 1 = true := by decide +kernel
theorem bin_75_237 : checkRange .r75 237 1 = true := by decide +kernel
theorem bin_75_238 : checkRange .r75 238 1 = true := by decide +kernel
theorem bin_75_239 : checkRange .r75 239 1 = true := by decide +kernel

theorem range_75_224 : Certified .r75 224 16 :=
  join (join (join (join (certify bin_75_224) (certify bin_75_225)) (join (certify bin_75_226) (certify bin_75_227))) (join (join (certify bin_75_228) (certify bin_75_229)) (join (certify bin_75_230) (certify bin_75_231)))) (join (join (join (certify bin_75_232) (certify bin_75_233)) (join (certify bin_75_234) (certify bin_75_235))) (join (join (certify bin_75_236) (certify bin_75_237)) (join (certify bin_75_238) (certify bin_75_239))))

end GlobalOptimality.MovingArc.PackedTicks
