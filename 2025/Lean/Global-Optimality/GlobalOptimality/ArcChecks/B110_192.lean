import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_192 : checkRange .r110 192 1 = true := by decide +kernel
theorem bin_110_193 : checkRange .r110 193 1 = true := by decide +kernel
theorem bin_110_194 : checkRange .r110 194 1 = true := by decide +kernel
theorem bin_110_195 : checkRange .r110 195 1 = true := by decide +kernel
theorem bin_110_196 : checkRange .r110 196 1 = true := by decide +kernel
theorem bin_110_197 : checkRange .r110 197 1 = true := by decide +kernel
theorem bin_110_198 : checkRange .r110 198 1 = true := by decide +kernel
theorem bin_110_199 : checkRange .r110 199 1 = true := by decide +kernel
theorem bin_110_200 : checkRange .r110 200 1 = true := by decide +kernel
theorem bin_110_201 : checkRange .r110 201 1 = true := by decide +kernel
theorem bin_110_202 : checkRange .r110 202 1 = true := by decide +kernel
theorem bin_110_203 : checkRange .r110 203 1 = true := by decide +kernel
theorem bin_110_204 : checkRange .r110 204 1 = true := by decide +kernel
theorem bin_110_205 : checkRange .r110 205 1 = true := by decide +kernel
theorem bin_110_206 : checkRange .r110 206 1 = true := by decide +kernel
theorem bin_110_207 : checkRange .r110 207 1 = true := by decide +kernel

theorem range_110_192 : Certified .r110 192 16 :=
  join (join (join (join (certify bin_110_192) (certify bin_110_193)) (join (certify bin_110_194) (certify bin_110_195))) (join (join (certify bin_110_196) (certify bin_110_197)) (join (certify bin_110_198) (certify bin_110_199)))) (join (join (join (certify bin_110_200) (certify bin_110_201)) (join (certify bin_110_202) (certify bin_110_203))) (join (join (certify bin_110_204) (certify bin_110_205)) (join (certify bin_110_206) (certify bin_110_207))))

end GlobalOptimality.MovingArc.PackedTicks
