import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_240 : checkRange .r110 240 1 = true := by decide +kernel
theorem bin_110_241 : checkRange .r110 241 1 = true := by decide +kernel
theorem bin_110_242 : checkRange .r110 242 1 = true := by decide +kernel
theorem bin_110_243 : checkRange .r110 243 1 = true := by decide +kernel
theorem bin_110_244 : checkRange .r110 244 1 = true := by decide +kernel
theorem bin_110_245 : checkRange .r110 245 1 = true := by decide +kernel
theorem bin_110_246 : checkRange .r110 246 1 = true := by decide +kernel
theorem bin_110_247 : checkRange .r110 247 1 = true := by decide +kernel
theorem bin_110_248 : checkRange .r110 248 1 = true := by decide +kernel
theorem bin_110_249 : checkRange .r110 249 1 = true := by decide +kernel
theorem bin_110_250 : checkRange .r110 250 1 = true := by decide +kernel
theorem bin_110_251 : checkRange .r110 251 1 = true := by decide +kernel
theorem bin_110_252 : checkRange .r110 252 1 = true := by decide +kernel
theorem bin_110_253 : checkRange .r110 253 1 = true := by decide +kernel
theorem bin_110_254 : checkRange .r110 254 1 = true := by decide +kernel
theorem bin_110_255 : checkRange .r110 255 1 = true := by decide +kernel

theorem range_110_240 : Certified .r110 240 16 :=
  join (join (join (join (certify bin_110_240) (certify bin_110_241)) (join (certify bin_110_242) (certify bin_110_243))) (join (join (certify bin_110_244) (certify bin_110_245)) (join (certify bin_110_246) (certify bin_110_247)))) (join (join (join (certify bin_110_248) (certify bin_110_249)) (join (certify bin_110_250) (certify bin_110_251))) (join (join (certify bin_110_252) (certify bin_110_253)) (join (certify bin_110_254) (certify bin_110_255))))

end GlobalOptimality.MovingArc.PackedTicks
