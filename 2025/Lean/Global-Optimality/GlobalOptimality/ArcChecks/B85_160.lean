import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_160 : checkRange .r85 160 1 = true := by decide +kernel
theorem bin_85_161 : checkRange .r85 161 1 = true := by decide +kernel
theorem bin_85_162 : checkRange .r85 162 1 = true := by decide +kernel
theorem bin_85_163 : checkRange .r85 163 1 = true := by decide +kernel
theorem bin_85_164 : checkRange .r85 164 1 = true := by decide +kernel
theorem bin_85_165 : checkRange .r85 165 1 = true := by decide +kernel
theorem bin_85_166 : checkRange .r85 166 1 = true := by decide +kernel
theorem bin_85_167 : checkRange .r85 167 1 = true := by decide +kernel
theorem bin_85_168 : checkRange .r85 168 1 = true := by decide +kernel
theorem bin_85_169 : checkRange .r85 169 1 = true := by decide +kernel
theorem bin_85_170 : checkRange .r85 170 1 = true := by decide +kernel
theorem bin_85_171 : checkRange .r85 171 1 = true := by decide +kernel
theorem bin_85_172 : checkRange .r85 172 1 = true := by decide +kernel
theorem bin_85_173 : checkRange .r85 173 1 = true := by decide +kernel
theorem bin_85_174 : checkRange .r85 174 1 = true := by decide +kernel
theorem bin_85_175 : checkRange .r85 175 1 = true := by decide +kernel

theorem range_85_160 : Certified .r85 160 16 :=
  join (join (join (join (certify bin_85_160) (certify bin_85_161)) (join (certify bin_85_162) (certify bin_85_163))) (join (join (certify bin_85_164) (certify bin_85_165)) (join (certify bin_85_166) (certify bin_85_167)))) (join (join (join (certify bin_85_168) (certify bin_85_169)) (join (certify bin_85_170) (certify bin_85_171))) (join (join (certify bin_85_172) (certify bin_85_173)) (join (certify bin_85_174) (certify bin_85_175))))

end GlobalOptimality.MovingArc.PackedTicks
