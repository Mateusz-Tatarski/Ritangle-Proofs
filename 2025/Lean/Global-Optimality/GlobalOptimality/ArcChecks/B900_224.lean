import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_224 : checkRange .r900 224 1 = true := by decide +kernel
theorem bin_900_225 : checkRange .r900 225 1 = true := by decide +kernel
theorem bin_900_226 : checkRange .r900 226 1 = true := by decide +kernel
theorem bin_900_227 : checkRange .r900 227 1 = true := by decide +kernel
theorem bin_900_228 : checkRange .r900 228 1 = true := by decide +kernel
theorem bin_900_229 : checkRange .r900 229 1 = true := by decide +kernel
theorem bin_900_230 : checkRange .r900 230 1 = true := by decide +kernel
theorem bin_900_231 : checkRange .r900 231 1 = true := by decide +kernel
theorem bin_900_232 : checkRange .r900 232 1 = true := by decide +kernel
theorem bin_900_233 : checkRange .r900 233 1 = true := by decide +kernel
theorem bin_900_234 : checkRange .r900 234 1 = true := by decide +kernel
theorem bin_900_235 : checkRange .r900 235 1 = true := by decide +kernel
theorem bin_900_236 : checkRange .r900 236 1 = true := by decide +kernel
theorem bin_900_237 : checkRange .r900 237 1 = true := by decide +kernel
theorem bin_900_238 : checkRange .r900 238 1 = true := by decide +kernel
theorem bin_900_239 : checkRange .r900 239 1 = true := by decide +kernel

theorem range_900_224 : Certified .r900 224 16 :=
  join (join (join (join (certify bin_900_224) (certify bin_900_225)) (join (certify bin_900_226) (certify bin_900_227))) (join (join (certify bin_900_228) (certify bin_900_229)) (join (certify bin_900_230) (certify bin_900_231)))) (join (join (join (certify bin_900_232) (certify bin_900_233)) (join (certify bin_900_234) (certify bin_900_235))) (join (join (certify bin_900_236) (certify bin_900_237)) (join (certify bin_900_238) (certify bin_900_239))))

end GlobalOptimality.MovingArc.PackedTicks
