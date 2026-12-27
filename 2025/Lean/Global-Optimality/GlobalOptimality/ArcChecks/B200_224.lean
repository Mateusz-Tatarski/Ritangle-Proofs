import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_224 : checkRange .r200 224 1 = true := by decide +kernel
theorem bin_200_225 : checkRange .r200 225 1 = true := by decide +kernel
theorem bin_200_226 : checkRange .r200 226 1 = true := by decide +kernel
theorem bin_200_227 : checkRange .r200 227 1 = true := by decide +kernel
theorem bin_200_228 : checkRange .r200 228 1 = true := by decide +kernel
theorem bin_200_229 : checkRange .r200 229 1 = true := by decide +kernel
theorem bin_200_230 : checkRange .r200 230 1 = true := by decide +kernel
theorem bin_200_231 : checkRange .r200 231 1 = true := by decide +kernel
theorem bin_200_232 : checkRange .r200 232 1 = true := by decide +kernel
theorem bin_200_233 : checkRange .r200 233 1 = true := by decide +kernel
theorem bin_200_234 : checkRange .r200 234 1 = true := by decide +kernel
theorem bin_200_235 : checkRange .r200 235 1 = true := by decide +kernel
theorem bin_200_236 : checkRange .r200 236 1 = true := by decide +kernel
theorem bin_200_237 : checkRange .r200 237 1 = true := by decide +kernel
theorem bin_200_238 : checkRange .r200 238 1 = true := by decide +kernel
theorem bin_200_239 : checkRange .r200 239 1 = true := by decide +kernel

theorem range_200_224 : Certified .r200 224 16 :=
  join (join (join (join (certify bin_200_224) (certify bin_200_225)) (join (certify bin_200_226) (certify bin_200_227))) (join (join (certify bin_200_228) (certify bin_200_229)) (join (certify bin_200_230) (certify bin_200_231)))) (join (join (join (certify bin_200_232) (certify bin_200_233)) (join (certify bin_200_234) (certify bin_200_235))) (join (join (certify bin_200_236) (certify bin_200_237)) (join (certify bin_200_238) (certify bin_200_239))))

end GlobalOptimality.MovingArc.PackedTicks
