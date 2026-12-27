import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_160 : checkRange .r900 160 1 = true := by decide +kernel
theorem bin_900_161 : checkRange .r900 161 1 = true := by decide +kernel
theorem bin_900_162 : checkRange .r900 162 1 = true := by decide +kernel
theorem bin_900_163 : checkRange .r900 163 1 = true := by decide +kernel
theorem bin_900_164 : checkRange .r900 164 1 = true := by decide +kernel
theorem bin_900_165 : checkRange .r900 165 1 = true := by decide +kernel
theorem bin_900_166 : checkRange .r900 166 1 = true := by decide +kernel
theorem bin_900_167 : checkRange .r900 167 1 = true := by decide +kernel
theorem bin_900_168 : checkRange .r900 168 1 = true := by decide +kernel
theorem bin_900_169 : checkRange .r900 169 1 = true := by decide +kernel
theorem bin_900_170 : checkRange .r900 170 1 = true := by decide +kernel
theorem bin_900_171 : checkRange .r900 171 1 = true := by decide +kernel
theorem bin_900_172 : checkRange .r900 172 1 = true := by decide +kernel
theorem bin_900_173 : checkRange .r900 173 1 = true := by decide +kernel
theorem bin_900_174 : checkRange .r900 174 1 = true := by decide +kernel
theorem bin_900_175 : checkRange .r900 175 1 = true := by decide +kernel

theorem range_900_160 : Certified .r900 160 16 :=
  join (join (join (join (certify bin_900_160) (certify bin_900_161)) (join (certify bin_900_162) (certify bin_900_163))) (join (join (certify bin_900_164) (certify bin_900_165)) (join (certify bin_900_166) (certify bin_900_167)))) (join (join (join (certify bin_900_168) (certify bin_900_169)) (join (certify bin_900_170) (certify bin_900_171))) (join (join (certify bin_900_172) (certify bin_900_173)) (join (certify bin_900_174) (certify bin_900_175))))

end GlobalOptimality.MovingArc.PackedTicks
