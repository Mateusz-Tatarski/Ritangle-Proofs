import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_192 : checkRange .r150 192 1 = true := by decide +kernel
theorem bin_150_193 : checkRange .r150 193 1 = true := by decide +kernel
theorem bin_150_194 : checkRange .r150 194 1 = true := by decide +kernel
theorem bin_150_195 : checkRange .r150 195 1 = true := by decide +kernel
theorem bin_150_196 : checkRange .r150 196 1 = true := by decide +kernel
theorem bin_150_197 : checkRange .r150 197 1 = true := by decide +kernel
theorem bin_150_198 : checkRange .r150 198 1 = true := by decide +kernel
theorem bin_150_199 : checkRange .r150 199 1 = true := by decide +kernel
theorem bin_150_200 : checkRange .r150 200 1 = true := by decide +kernel
theorem bin_150_201 : checkRange .r150 201 1 = true := by decide +kernel
theorem bin_150_202 : checkRange .r150 202 1 = true := by decide +kernel
theorem bin_150_203 : checkRange .r150 203 1 = true := by decide +kernel
theorem bin_150_204 : checkRange .r150 204 1 = true := by decide +kernel
theorem bin_150_205 : checkRange .r150 205 1 = true := by decide +kernel
theorem bin_150_206 : checkRange .r150 206 1 = true := by decide +kernel
theorem bin_150_207 : checkRange .r150 207 1 = true := by decide +kernel

theorem range_150_192 : Certified .r150 192 16 :=
  join (join (join (join (certify bin_150_192) (certify bin_150_193)) (join (certify bin_150_194) (certify bin_150_195))) (join (join (certify bin_150_196) (certify bin_150_197)) (join (certify bin_150_198) (certify bin_150_199)))) (join (join (join (certify bin_150_200) (certify bin_150_201)) (join (certify bin_150_202) (certify bin_150_203))) (join (join (certify bin_150_204) (certify bin_150_205)) (join (certify bin_150_206) (certify bin_150_207))))

end GlobalOptimality.MovingArc.PackedTicks
