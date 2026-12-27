import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_240 : checkRange .r900 240 1 = true := by decide +kernel
theorem bin_900_241 : checkRange .r900 241 1 = true := by decide +kernel
theorem bin_900_242 : checkRange .r900 242 1 = true := by decide +kernel
theorem bin_900_243 : checkRange .r900 243 1 = true := by decide +kernel
theorem bin_900_244 : checkRange .r900 244 1 = true := by decide +kernel
theorem bin_900_245 : checkRange .r900 245 1 = true := by decide +kernel
theorem bin_900_246 : checkRange .r900 246 1 = true := by decide +kernel
theorem bin_900_247 : checkRange .r900 247 1 = true := by decide +kernel
theorem bin_900_248 : checkRange .r900 248 1 = true := by decide +kernel
theorem bin_900_249 : checkRange .r900 249 1 = true := by decide +kernel
theorem bin_900_250 : checkRange .r900 250 1 = true := by decide +kernel
theorem bin_900_251 : checkRange .r900 251 1 = true := by decide +kernel
theorem bin_900_252 : checkRange .r900 252 1 = true := by decide +kernel
theorem bin_900_253 : checkRange .r900 253 1 = true := by decide +kernel
theorem bin_900_254 : checkRange .r900 254 1 = true := by decide +kernel
theorem bin_900_255 : checkRange .r900 255 1 = true := by decide +kernel

theorem range_900_240 : Certified .r900 240 16 :=
  join (join (join (join (certify bin_900_240) (certify bin_900_241)) (join (certify bin_900_242) (certify bin_900_243))) (join (join (certify bin_900_244) (certify bin_900_245)) (join (certify bin_900_246) (certify bin_900_247)))) (join (join (join (certify bin_900_248) (certify bin_900_249)) (join (certify bin_900_250) (certify bin_900_251))) (join (join (certify bin_900_252) (certify bin_900_253)) (join (certify bin_900_254) (certify bin_900_255))))

end GlobalOptimality.MovingArc.PackedTicks
