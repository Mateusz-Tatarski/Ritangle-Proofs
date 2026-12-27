import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_240 : checkRange .r85 240 1 = true := by decide +kernel
theorem bin_85_241 : checkRange .r85 241 1 = true := by decide +kernel
theorem bin_85_242 : checkRange .r85 242 1 = true := by decide +kernel
theorem bin_85_243 : checkRange .r85 243 1 = true := by decide +kernel
theorem bin_85_244 : checkRange .r85 244 1 = true := by decide +kernel
theorem bin_85_245 : checkRange .r85 245 1 = true := by decide +kernel
theorem bin_85_246 : checkRange .r85 246 1 = true := by decide +kernel
theorem bin_85_247 : checkRange .r85 247 1 = true := by decide +kernel
theorem bin_85_248 : checkRange .r85 248 1 = true := by decide +kernel
theorem bin_85_249 : checkRange .r85 249 1 = true := by decide +kernel
theorem bin_85_250 : checkRange .r85 250 1 = true := by decide +kernel
theorem bin_85_251 : checkRange .r85 251 1 = true := by decide +kernel
theorem bin_85_252 : checkRange .r85 252 1 = true := by decide +kernel
theorem bin_85_253 : checkRange .r85 253 1 = true := by decide +kernel
theorem bin_85_254 : checkRange .r85 254 1 = true := by decide +kernel
theorem bin_85_255 : checkRange .r85 255 1 = true := by decide +kernel

theorem range_85_240 : Certified .r85 240 16 :=
  join (join (join (join (certify bin_85_240) (certify bin_85_241)) (join (certify bin_85_242) (certify bin_85_243))) (join (join (certify bin_85_244) (certify bin_85_245)) (join (certify bin_85_246) (certify bin_85_247)))) (join (join (join (certify bin_85_248) (certify bin_85_249)) (join (certify bin_85_250) (certify bin_85_251))) (join (join (certify bin_85_252) (certify bin_85_253)) (join (certify bin_85_254) (certify bin_85_255))))

end GlobalOptimality.MovingArc.PackedTicks
