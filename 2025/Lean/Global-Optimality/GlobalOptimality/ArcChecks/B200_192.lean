import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_192 : checkRange .r200 192 1 = true := by decide +kernel
theorem bin_200_193 : checkRange .r200 193 1 = true := by decide +kernel
theorem bin_200_194 : checkRange .r200 194 1 = true := by decide +kernel
theorem bin_200_195 : checkRange .r200 195 1 = true := by decide +kernel
theorem bin_200_196 : checkRange .r200 196 1 = true := by decide +kernel
theorem bin_200_197 : checkRange .r200 197 1 = true := by decide +kernel
theorem bin_200_198 : checkRange .r200 198 1 = true := by decide +kernel
theorem bin_200_199 : checkRange .r200 199 1 = true := by decide +kernel
theorem bin_200_200 : checkRange .r200 200 1 = true := by decide +kernel
theorem bin_200_201 : checkRange .r200 201 1 = true := by decide +kernel
theorem bin_200_202 : checkRange .r200 202 1 = true := by decide +kernel
theorem bin_200_203 : checkRange .r200 203 1 = true := by decide +kernel
theorem bin_200_204 : checkRange .r200 204 1 = true := by decide +kernel
theorem bin_200_205 : checkRange .r200 205 1 = true := by decide +kernel
theorem bin_200_206 : checkRange .r200 206 1 = true := by decide +kernel
theorem bin_200_207 : checkRange .r200 207 1 = true := by decide +kernel

theorem range_200_192 : Certified .r200 192 16 :=
  join (join (join (join (certify bin_200_192) (certify bin_200_193)) (join (certify bin_200_194) (certify bin_200_195))) (join (join (certify bin_200_196) (certify bin_200_197)) (join (certify bin_200_198) (certify bin_200_199)))) (join (join (join (certify bin_200_200) (certify bin_200_201)) (join (certify bin_200_202) (certify bin_200_203))) (join (join (certify bin_200_204) (certify bin_200_205)) (join (certify bin_200_206) (certify bin_200_207))))

end GlobalOptimality.MovingArc.PackedTicks
