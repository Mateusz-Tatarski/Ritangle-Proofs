import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_192 : checkRange .r85 192 1 = true := by decide +kernel
theorem bin_85_193 : checkRange .r85 193 1 = true := by decide +kernel
theorem bin_85_194 : checkRange .r85 194 1 = true := by decide +kernel
theorem bin_85_195 : checkRange .r85 195 1 = true := by decide +kernel
theorem bin_85_196 : checkRange .r85 196 1 = true := by decide +kernel
theorem bin_85_197 : checkRange .r85 197 1 = true := by decide +kernel
theorem bin_85_198 : checkRange .r85 198 1 = true := by decide +kernel
theorem bin_85_199 : checkRange .r85 199 1 = true := by decide +kernel
theorem bin_85_200 : checkRange .r85 200 1 = true := by decide +kernel
theorem bin_85_201 : checkRange .r85 201 1 = true := by decide +kernel
theorem bin_85_202 : checkRange .r85 202 1 = true := by decide +kernel
theorem bin_85_203 : checkRange .r85 203 1 = true := by decide +kernel
theorem bin_85_204 : checkRange .r85 204 1 = true := by decide +kernel
theorem bin_85_205 : checkRange .r85 205 1 = true := by decide +kernel
theorem bin_85_206 : checkRange .r85 206 1 = true := by decide +kernel
theorem bin_85_207 : checkRange .r85 207 1 = true := by decide +kernel

theorem range_85_192 : Certified .r85 192 16 :=
  join (join (join (join (certify bin_85_192) (certify bin_85_193)) (join (certify bin_85_194) (certify bin_85_195))) (join (join (certify bin_85_196) (certify bin_85_197)) (join (certify bin_85_198) (certify bin_85_199)))) (join (join (join (certify bin_85_200) (certify bin_85_201)) (join (certify bin_85_202) (certify bin_85_203))) (join (join (certify bin_85_204) (certify bin_85_205)) (join (certify bin_85_206) (certify bin_85_207))))

end GlobalOptimality.MovingArc.PackedTicks
