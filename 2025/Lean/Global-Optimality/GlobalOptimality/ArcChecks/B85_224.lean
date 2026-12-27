import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_224 : checkRange .r85 224 1 = true := by decide +kernel
theorem bin_85_225 : checkRange .r85 225 1 = true := by decide +kernel
theorem bin_85_226 : checkRange .r85 226 1 = true := by decide +kernel
theorem bin_85_227 : checkRange .r85 227 1 = true := by decide +kernel
theorem bin_85_228 : checkRange .r85 228 1 = true := by decide +kernel
theorem bin_85_229 : checkRange .r85 229 1 = true := by decide +kernel
theorem bin_85_230 : checkRange .r85 230 1 = true := by decide +kernel
theorem bin_85_231 : checkRange .r85 231 1 = true := by decide +kernel
theorem bin_85_232 : checkRange .r85 232 1 = true := by decide +kernel
theorem bin_85_233 : checkRange .r85 233 1 = true := by decide +kernel
theorem bin_85_234 : checkRange .r85 234 1 = true := by decide +kernel
theorem bin_85_235 : checkRange .r85 235 1 = true := by decide +kernel
theorem bin_85_236 : checkRange .r85 236 1 = true := by decide +kernel
theorem bin_85_237 : checkRange .r85 237 1 = true := by decide +kernel
theorem bin_85_238 : checkRange .r85 238 1 = true := by decide +kernel
theorem bin_85_239 : checkRange .r85 239 1 = true := by decide +kernel

theorem range_85_224 : Certified .r85 224 16 :=
  join (join (join (join (certify bin_85_224) (certify bin_85_225)) (join (certify bin_85_226) (certify bin_85_227))) (join (join (certify bin_85_228) (certify bin_85_229)) (join (certify bin_85_230) (certify bin_85_231)))) (join (join (join (certify bin_85_232) (certify bin_85_233)) (join (certify bin_85_234) (certify bin_85_235))) (join (join (certify bin_85_236) (certify bin_85_237)) (join (certify bin_85_238) (certify bin_85_239))))

end GlobalOptimality.MovingArc.PackedTicks
