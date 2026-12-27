import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_160 : checkRange .r200 160 1 = true := by decide +kernel
theorem bin_200_161 : checkRange .r200 161 1 = true := by decide +kernel
theorem bin_200_162 : checkRange .r200 162 1 = true := by decide +kernel
theorem bin_200_163 : checkRange .r200 163 1 = true := by decide +kernel
theorem bin_200_164 : checkRange .r200 164 1 = true := by decide +kernel
theorem bin_200_165 : checkRange .r200 165 1 = true := by decide +kernel
theorem bin_200_166 : checkRange .r200 166 1 = true := by decide +kernel
theorem bin_200_167 : checkRange .r200 167 1 = true := by decide +kernel
theorem bin_200_168 : checkRange .r200 168 1 = true := by decide +kernel
theorem bin_200_169 : checkRange .r200 169 1 = true := by decide +kernel
theorem bin_200_170 : checkRange .r200 170 1 = true := by decide +kernel
theorem bin_200_171 : checkRange .r200 171 1 = true := by decide +kernel
theorem bin_200_172 : checkRange .r200 172 1 = true := by decide +kernel
theorem bin_200_173 : checkRange .r200 173 1 = true := by decide +kernel
theorem bin_200_174 : checkRange .r200 174 1 = true := by decide +kernel
theorem bin_200_175 : checkRange .r200 175 1 = true := by decide +kernel

theorem range_200_160 : Certified .r200 160 16 :=
  join (join (join (join (certify bin_200_160) (certify bin_200_161)) (join (certify bin_200_162) (certify bin_200_163))) (join (join (certify bin_200_164) (certify bin_200_165)) (join (certify bin_200_166) (certify bin_200_167)))) (join (join (join (certify bin_200_168) (certify bin_200_169)) (join (certify bin_200_170) (certify bin_200_171))) (join (join (certify bin_200_172) (certify bin_200_173)) (join (certify bin_200_174) (certify bin_200_175))))

end GlobalOptimality.MovingArc.PackedTicks
