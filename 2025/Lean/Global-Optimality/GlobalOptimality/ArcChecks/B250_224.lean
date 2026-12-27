import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_224 : checkRange .r250 224 1 = true := by decide +kernel
theorem bin_250_225 : checkRange .r250 225 1 = true := by decide +kernel
theorem bin_250_226 : checkRange .r250 226 1 = true := by decide +kernel
theorem bin_250_227 : checkRange .r250 227 1 = true := by decide +kernel
theorem bin_250_228 : checkRange .r250 228 1 = true := by decide +kernel
theorem bin_250_229 : checkRange .r250 229 1 = true := by decide +kernel
theorem bin_250_230 : checkRange .r250 230 1 = true := by decide +kernel
theorem bin_250_231 : checkRange .r250 231 1 = true := by decide +kernel
theorem bin_250_232 : checkRange .r250 232 1 = true := by decide +kernel
theorem bin_250_233 : checkRange .r250 233 1 = true := by decide +kernel
theorem bin_250_234 : checkRange .r250 234 1 = true := by decide +kernel
theorem bin_250_235 : checkRange .r250 235 1 = true := by decide +kernel
theorem bin_250_236 : checkRange .r250 236 1 = true := by decide +kernel
theorem bin_250_237 : checkRange .r250 237 1 = true := by decide +kernel
theorem bin_250_238 : checkRange .r250 238 1 = true := by decide +kernel
theorem bin_250_239 : checkRange .r250 239 1 = true := by decide +kernel

theorem range_250_224 : Certified .r250 224 16 :=
  join (join (join (join (certify bin_250_224) (certify bin_250_225)) (join (certify bin_250_226) (certify bin_250_227))) (join (join (certify bin_250_228) (certify bin_250_229)) (join (certify bin_250_230) (certify bin_250_231)))) (join (join (join (certify bin_250_232) (certify bin_250_233)) (join (certify bin_250_234) (certify bin_250_235))) (join (join (certify bin_250_236) (certify bin_250_237)) (join (certify bin_250_238) (certify bin_250_239))))

end GlobalOptimality.MovingArc.PackedTicks
