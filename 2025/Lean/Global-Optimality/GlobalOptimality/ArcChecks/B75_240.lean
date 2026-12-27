import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_240 : checkRange .r75 240 1 = true := by decide +kernel
theorem bin_75_241 : checkRange .r75 241 1 = true := by decide +kernel
theorem bin_75_242 : checkRange .r75 242 1 = true := by decide +kernel
theorem bin_75_243 : checkRange .r75 243 1 = true := by decide +kernel
theorem bin_75_244 : checkRange .r75 244 1 = true := by decide +kernel
theorem bin_75_245 : checkRange .r75 245 1 = true := by decide +kernel
theorem bin_75_246 : checkRange .r75 246 1 = true := by decide +kernel
theorem bin_75_247 : checkRange .r75 247 1 = true := by decide +kernel
theorem bin_75_248 : checkRange .r75 248 1 = true := by decide +kernel
theorem bin_75_249 : checkRange .r75 249 1 = true := by decide +kernel
theorem bin_75_250 : checkRange .r75 250 1 = true := by decide +kernel
theorem bin_75_251 : checkRange .r75 251 1 = true := by decide +kernel
theorem bin_75_252 : checkRange .r75 252 1 = true := by decide +kernel
theorem bin_75_253 : checkRange .r75 253 1 = true := by decide +kernel
theorem bin_75_254 : checkRange .r75 254 1 = true := by decide +kernel
theorem bin_75_255 : checkRange .r75 255 1 = true := by decide +kernel

theorem range_75_240 : Certified .r75 240 16 :=
  join (join (join (join (certify bin_75_240) (certify bin_75_241)) (join (certify bin_75_242) (certify bin_75_243))) (join (join (certify bin_75_244) (certify bin_75_245)) (join (certify bin_75_246) (certify bin_75_247)))) (join (join (join (certify bin_75_248) (certify bin_75_249)) (join (certify bin_75_250) (certify bin_75_251))) (join (join (certify bin_75_252) (certify bin_75_253)) (join (certify bin_75_254) (certify bin_75_255))))

end GlobalOptimality.MovingArc.PackedTicks
