import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_224 : checkRange .r150 224 1 = true := by decide +kernel
theorem bin_150_225 : checkRange .r150 225 1 = true := by decide +kernel
theorem bin_150_226 : checkRange .r150 226 1 = true := by decide +kernel
theorem bin_150_227 : checkRange .r150 227 1 = true := by decide +kernel
theorem bin_150_228 : checkRange .r150 228 1 = true := by decide +kernel
theorem bin_150_229 : checkRange .r150 229 1 = true := by decide +kernel
theorem bin_150_230 : checkRange .r150 230 1 = true := by decide +kernel
theorem bin_150_231 : checkRange .r150 231 1 = true := by decide +kernel
theorem bin_150_232 : checkRange .r150 232 1 = true := by decide +kernel
theorem bin_150_233 : checkRange .r150 233 1 = true := by decide +kernel
theorem bin_150_234 : checkRange .r150 234 1 = true := by decide +kernel
theorem bin_150_235 : checkRange .r150 235 1 = true := by decide +kernel
theorem bin_150_236 : checkRange .r150 236 1 = true := by decide +kernel
theorem bin_150_237 : checkRange .r150 237 1 = true := by decide +kernel
theorem bin_150_238 : checkRange .r150 238 1 = true := by decide +kernel
theorem bin_150_239 : checkRange .r150 239 1 = true := by decide +kernel

theorem range_150_224 : Certified .r150 224 16 :=
  join (join (join (join (certify bin_150_224) (certify bin_150_225)) (join (certify bin_150_226) (certify bin_150_227))) (join (join (certify bin_150_228) (certify bin_150_229)) (join (certify bin_150_230) (certify bin_150_231)))) (join (join (join (certify bin_150_232) (certify bin_150_233)) (join (certify bin_150_234) (certify bin_150_235))) (join (join (certify bin_150_236) (certify bin_150_237)) (join (certify bin_150_238) (certify bin_150_239))))

end GlobalOptimality.MovingArc.PackedTicks
