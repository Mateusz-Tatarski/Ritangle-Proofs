import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_240 : checkRange .r200 240 1 = true := by decide +kernel
theorem bin_200_241 : checkRange .r200 241 1 = true := by decide +kernel
theorem bin_200_242 : checkRange .r200 242 1 = true := by decide +kernel
theorem bin_200_243 : checkRange .r200 243 1 = true := by decide +kernel
theorem bin_200_244 : checkRange .r200 244 1 = true := by decide +kernel
theorem bin_200_245 : checkRange .r200 245 1 = true := by decide +kernel
theorem bin_200_246 : checkRange .r200 246 1 = true := by decide +kernel
theorem bin_200_247 : checkRange .r200 247 1 = true := by decide +kernel
theorem bin_200_248 : checkRange .r200 248 1 = true := by decide +kernel
theorem bin_200_249 : checkRange .r200 249 1 = true := by decide +kernel
theorem bin_200_250 : checkRange .r200 250 1 = true := by decide +kernel
theorem bin_200_251 : checkRange .r200 251 1 = true := by decide +kernel
theorem bin_200_252 : checkRange .r200 252 1 = true := by decide +kernel
theorem bin_200_253 : checkRange .r200 253 1 = true := by decide +kernel
theorem bin_200_254 : checkRange .r200 254 1 = true := by decide +kernel
theorem bin_200_255 : checkRange .r200 255 1 = true := by decide +kernel

theorem range_200_240 : Certified .r200 240 16 :=
  join (join (join (join (certify bin_200_240) (certify bin_200_241)) (join (certify bin_200_242) (certify bin_200_243))) (join (join (certify bin_200_244) (certify bin_200_245)) (join (certify bin_200_246) (certify bin_200_247)))) (join (join (join (certify bin_200_248) (certify bin_200_249)) (join (certify bin_200_250) (certify bin_200_251))) (join (join (certify bin_200_252) (certify bin_200_253)) (join (certify bin_200_254) (certify bin_200_255))))

end GlobalOptimality.MovingArc.PackedTicks
