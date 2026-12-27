import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_224 : checkRange .r110 224 1 = true := by decide +kernel
theorem bin_110_225 : checkRange .r110 225 1 = true := by decide +kernel
theorem bin_110_226 : checkRange .r110 226 1 = true := by decide +kernel
theorem bin_110_227 : checkRange .r110 227 1 = true := by decide +kernel
theorem bin_110_228 : checkRange .r110 228 1 = true := by decide +kernel
theorem bin_110_229 : checkRange .r110 229 1 = true := by decide +kernel
theorem bin_110_230 : checkRange .r110 230 1 = true := by decide +kernel
theorem bin_110_231 : checkRange .r110 231 1 = true := by decide +kernel
theorem bin_110_232 : checkRange .r110 232 1 = true := by decide +kernel
theorem bin_110_233 : checkRange .r110 233 1 = true := by decide +kernel
theorem bin_110_234 : checkRange .r110 234 1 = true := by decide +kernel
theorem bin_110_235 : checkRange .r110 235 1 = true := by decide +kernel
theorem bin_110_236 : checkRange .r110 236 1 = true := by decide +kernel
theorem bin_110_237 : checkRange .r110 237 1 = true := by decide +kernel
theorem bin_110_238 : checkRange .r110 238 1 = true := by decide +kernel
theorem bin_110_239 : checkRange .r110 239 1 = true := by decide +kernel

theorem range_110_224 : Certified .r110 224 16 :=
  join (join (join (join (certify bin_110_224) (certify bin_110_225)) (join (certify bin_110_226) (certify bin_110_227))) (join (join (certify bin_110_228) (certify bin_110_229)) (join (certify bin_110_230) (certify bin_110_231)))) (join (join (join (certify bin_110_232) (certify bin_110_233)) (join (certify bin_110_234) (certify bin_110_235))) (join (join (certify bin_110_236) (certify bin_110_237)) (join (certify bin_110_238) (certify bin_110_239))))

end GlobalOptimality.MovingArc.PackedTicks
