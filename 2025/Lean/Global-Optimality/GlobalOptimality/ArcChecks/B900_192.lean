import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_192 : checkRange .r900 192 1 = true := by decide +kernel
theorem bin_900_193 : checkRange .r900 193 1 = true := by decide +kernel
theorem bin_900_194 : checkRange .r900 194 1 = true := by decide +kernel
theorem bin_900_195 : checkRange .r900 195 1 = true := by decide +kernel
theorem bin_900_196 : checkRange .r900 196 1 = true := by decide +kernel
theorem bin_900_197 : checkRange .r900 197 1 = true := by decide +kernel
theorem bin_900_198 : checkRange .r900 198 1 = true := by decide +kernel
theorem bin_900_199 : checkRange .r900 199 1 = true := by decide +kernel
theorem bin_900_200 : checkRange .r900 200 1 = true := by decide +kernel
theorem bin_900_201 : checkRange .r900 201 1 = true := by decide +kernel
theorem bin_900_202 : checkRange .r900 202 1 = true := by decide +kernel
theorem bin_900_203 : checkRange .r900 203 1 = true := by decide +kernel
theorem bin_900_204 : checkRange .r900 204 1 = true := by decide +kernel
theorem bin_900_205 : checkRange .r900 205 1 = true := by decide +kernel
theorem bin_900_206 : checkRange .r900 206 1 = true := by decide +kernel
theorem bin_900_207 : checkRange .r900 207 1 = true := by decide +kernel

theorem range_900_192 : Certified .r900 192 16 :=
  join (join (join (join (certify bin_900_192) (certify bin_900_193)) (join (certify bin_900_194) (certify bin_900_195))) (join (join (certify bin_900_196) (certify bin_900_197)) (join (certify bin_900_198) (certify bin_900_199)))) (join (join (join (certify bin_900_200) (certify bin_900_201)) (join (certify bin_900_202) (certify bin_900_203))) (join (join (certify bin_900_204) (certify bin_900_205)) (join (certify bin_900_206) (certify bin_900_207))))

end GlobalOptimality.MovingArc.PackedTicks
