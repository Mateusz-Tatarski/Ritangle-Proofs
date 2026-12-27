import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_240 : checkRange .r150 240 1 = true := by decide +kernel
theorem bin_150_241 : checkRange .r150 241 1 = true := by decide +kernel
theorem bin_150_242 : checkRange .r150 242 1 = true := by decide +kernel
theorem bin_150_243 : checkRange .r150 243 1 = true := by decide +kernel
theorem bin_150_244 : checkRange .r150 244 1 = true := by decide +kernel
theorem bin_150_245 : checkRange .r150 245 1 = true := by decide +kernel
theorem bin_150_246 : checkRange .r150 246 1 = true := by decide +kernel
theorem bin_150_247 : checkRange .r150 247 1 = true := by decide +kernel
theorem bin_150_248 : checkRange .r150 248 1 = true := by decide +kernel
theorem bin_150_249 : checkRange .r150 249 1 = true := by decide +kernel
theorem bin_150_250 : checkRange .r150 250 1 = true := by decide +kernel
theorem bin_150_251 : checkRange .r150 251 1 = true := by decide +kernel
theorem bin_150_252 : checkRange .r150 252 1 = true := by decide +kernel
theorem bin_150_253 : checkRange .r150 253 1 = true := by decide +kernel
theorem bin_150_254 : checkRange .r150 254 1 = true := by decide +kernel
theorem bin_150_255 : checkRange .r150 255 1 = true := by decide +kernel

theorem range_150_240 : Certified .r150 240 16 :=
  join (join (join (join (certify bin_150_240) (certify bin_150_241)) (join (certify bin_150_242) (certify bin_150_243))) (join (join (certify bin_150_244) (certify bin_150_245)) (join (certify bin_150_246) (certify bin_150_247)))) (join (join (join (certify bin_150_248) (certify bin_150_249)) (join (certify bin_150_250) (certify bin_150_251))) (join (join (certify bin_150_252) (certify bin_150_253)) (join (certify bin_150_254) (certify bin_150_255))))

end GlobalOptimality.MovingArc.PackedTicks
