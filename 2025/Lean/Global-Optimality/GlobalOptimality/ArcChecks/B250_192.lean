import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_192 : checkRange .r250 192 1 = true := by decide +kernel
theorem bin_250_193 : checkRange .r250 193 1 = true := by decide +kernel
theorem bin_250_194 : checkRange .r250 194 1 = true := by decide +kernel
theorem bin_250_195 : checkRange .r250 195 1 = true := by decide +kernel
theorem bin_250_196 : checkRange .r250 196 1 = true := by decide +kernel
theorem bin_250_197 : checkRange .r250 197 1 = true := by decide +kernel
theorem bin_250_198 : checkRange .r250 198 1 = true := by decide +kernel
theorem bin_250_199 : checkRange .r250 199 1 = true := by decide +kernel
theorem bin_250_200 : checkRange .r250 200 1 = true := by decide +kernel
theorem bin_250_201 : checkRange .r250 201 1 = true := by decide +kernel
theorem bin_250_202 : checkRange .r250 202 1 = true := by decide +kernel
theorem bin_250_203 : checkRange .r250 203 1 = true := by decide +kernel
theorem bin_250_204 : checkRange .r250 204 1 = true := by decide +kernel
theorem bin_250_205 : checkRange .r250 205 1 = true := by decide +kernel
theorem bin_250_206 : checkRange .r250 206 1 = true := by decide +kernel
theorem bin_250_207 : checkRange .r250 207 1 = true := by decide +kernel

theorem range_250_192 : Certified .r250 192 16 :=
  join (join (join (join (certify bin_250_192) (certify bin_250_193)) (join (certify bin_250_194) (certify bin_250_195))) (join (join (certify bin_250_196) (certify bin_250_197)) (join (certify bin_250_198) (certify bin_250_199)))) (join (join (join (certify bin_250_200) (certify bin_250_201)) (join (certify bin_250_202) (certify bin_250_203))) (join (join (certify bin_250_204) (certify bin_250_205)) (join (certify bin_250_206) (certify bin_250_207))))

end GlobalOptimality.MovingArc.PackedTicks
