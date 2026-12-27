import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_240 : checkRange .r250 240 1 = true := by decide +kernel
theorem bin_250_241 : checkRange .r250 241 1 = true := by decide +kernel
theorem bin_250_242 : checkRange .r250 242 1 = true := by decide +kernel
theorem bin_250_243 : checkRange .r250 243 1 = true := by decide +kernel
theorem bin_250_244 : checkRange .r250 244 1 = true := by decide +kernel
theorem bin_250_245 : checkRange .r250 245 1 = true := by decide +kernel
theorem bin_250_246 : checkRange .r250 246 1 = true := by decide +kernel
theorem bin_250_247 : checkRange .r250 247 1 = true := by decide +kernel
theorem bin_250_248 : checkRange .r250 248 1 = true := by decide +kernel
theorem bin_250_249 : checkRange .r250 249 1 = true := by decide +kernel
theorem bin_250_250 : checkRange .r250 250 1 = true := by decide +kernel
theorem bin_250_251 : checkRange .r250 251 1 = true := by decide +kernel
theorem bin_250_252 : checkRange .r250 252 1 = true := by decide +kernel
theorem bin_250_253 : checkRange .r250 253 1 = true := by decide +kernel
theorem bin_250_254 : checkRange .r250 254 1 = true := by decide +kernel
theorem bin_250_255 : checkRange .r250 255 1 = true := by decide +kernel

theorem range_250_240 : Certified .r250 240 16 :=
  join (join (join (join (certify bin_250_240) (certify bin_250_241)) (join (certify bin_250_242) (certify bin_250_243))) (join (join (certify bin_250_244) (certify bin_250_245)) (join (certify bin_250_246) (certify bin_250_247)))) (join (join (join (certify bin_250_248) (certify bin_250_249)) (join (certify bin_250_250) (certify bin_250_251))) (join (join (certify bin_250_252) (certify bin_250_253)) (join (certify bin_250_254) (certify bin_250_255))))

end GlobalOptimality.MovingArc.PackedTicks
