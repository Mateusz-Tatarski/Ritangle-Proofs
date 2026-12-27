import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_192 : checkRange .r75 192 1 = true := by decide +kernel
theorem bin_75_193 : checkRange .r75 193 1 = true := by decide +kernel
theorem bin_75_194 : checkRange .r75 194 1 = true := by decide +kernel
theorem bin_75_195 : checkRange .r75 195 1 = true := by decide +kernel
theorem bin_75_196 : checkRange .r75 196 1 = true := by decide +kernel
theorem bin_75_197 : checkRange .r75 197 1 = true := by decide +kernel
theorem bin_75_198 : checkRange .r75 198 1 = true := by decide +kernel
theorem bin_75_199 : checkRange .r75 199 1 = true := by decide +kernel
theorem bin_75_200 : checkRange .r75 200 1 = true := by decide +kernel
theorem bin_75_201 : checkRange .r75 201 1 = true := by decide +kernel
theorem bin_75_202 : checkRange .r75 202 1 = true := by decide +kernel
theorem bin_75_203 : checkRange .r75 203 1 = true := by decide +kernel
theorem bin_75_204 : checkRange .r75 204 1 = true := by decide +kernel
theorem bin_75_205 : checkRange .r75 205 1 = true := by decide +kernel
theorem bin_75_206 : checkRange .r75 206 1 = true := by decide +kernel
theorem bin_75_207 : checkRange .r75 207 1 = true := by decide +kernel

theorem range_75_192 : Certified .r75 192 16 :=
  join (join (join (join (certify bin_75_192) (certify bin_75_193)) (join (certify bin_75_194) (certify bin_75_195))) (join (join (certify bin_75_196) (certify bin_75_197)) (join (certify bin_75_198) (certify bin_75_199)))) (join (join (join (certify bin_75_200) (certify bin_75_201)) (join (certify bin_75_202) (certify bin_75_203))) (join (join (certify bin_75_204) (certify bin_75_205)) (join (certify bin_75_206) (certify bin_75_207))))

end GlobalOptimality.MovingArc.PackedTicks
