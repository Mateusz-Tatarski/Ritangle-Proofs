import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_160 : checkRange .r75 160 1 = true := by decide +kernel
theorem bin_75_161 : checkRange .r75 161 1 = true := by decide +kernel
theorem bin_75_162 : checkRange .r75 162 1 = true := by decide +kernel
theorem bin_75_163 : checkRange .r75 163 1 = true := by decide +kernel
theorem bin_75_164 : checkRange .r75 164 1 = true := by decide +kernel
theorem bin_75_165 : checkRange .r75 165 1 = true := by decide +kernel
theorem bin_75_166 : checkRange .r75 166 1 = true := by decide +kernel
theorem bin_75_167 : checkRange .r75 167 1 = true := by decide +kernel
theorem bin_75_168 : checkRange .r75 168 1 = true := by decide +kernel
theorem bin_75_169 : checkRange .r75 169 1 = true := by decide +kernel
theorem bin_75_170 : checkRange .r75 170 1 = true := by decide +kernel
theorem bin_75_171 : checkRange .r75 171 1 = true := by decide +kernel
theorem bin_75_172 : checkRange .r75 172 1 = true := by decide +kernel
theorem bin_75_173 : checkRange .r75 173 1 = true := by decide +kernel
theorem bin_75_174 : checkRange .r75 174 1 = true := by decide +kernel
theorem bin_75_175 : checkRange .r75 175 1 = true := by decide +kernel

theorem range_75_160 : Certified .r75 160 16 :=
  join (join (join (join (certify bin_75_160) (certify bin_75_161)) (join (certify bin_75_162) (certify bin_75_163))) (join (join (certify bin_75_164) (certify bin_75_165)) (join (certify bin_75_166) (certify bin_75_167)))) (join (join (join (certify bin_75_168) (certify bin_75_169)) (join (certify bin_75_170) (certify bin_75_171))) (join (join (certify bin_75_172) (certify bin_75_173)) (join (certify bin_75_174) (certify bin_75_175))))

end GlobalOptimality.MovingArc.PackedTicks
