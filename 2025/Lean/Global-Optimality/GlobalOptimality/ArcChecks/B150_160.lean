import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_160 : checkRange .r150 160 1 = true := by decide +kernel
theorem bin_150_161 : checkRange .r150 161 1 = true := by decide +kernel
theorem bin_150_162 : checkRange .r150 162 1 = true := by decide +kernel
theorem bin_150_163 : checkRange .r150 163 1 = true := by decide +kernel
theorem bin_150_164 : checkRange .r150 164 1 = true := by decide +kernel
theorem bin_150_165 : checkRange .r150 165 1 = true := by decide +kernel
theorem bin_150_166 : checkRange .r150 166 1 = true := by decide +kernel
theorem bin_150_167 : checkRange .r150 167 1 = true := by decide +kernel
theorem bin_150_168 : checkRange .r150 168 1 = true := by decide +kernel
theorem bin_150_169 : checkRange .r150 169 1 = true := by decide +kernel
theorem bin_150_170 : checkRange .r150 170 1 = true := by decide +kernel
theorem bin_150_171 : checkRange .r150 171 1 = true := by decide +kernel
theorem bin_150_172 : checkRange .r150 172 1 = true := by decide +kernel
theorem bin_150_173 : checkRange .r150 173 1 = true := by decide +kernel
theorem bin_150_174 : checkRange .r150 174 1 = true := by decide +kernel
theorem bin_150_175 : checkRange .r150 175 1 = true := by decide +kernel

theorem range_150_160 : Certified .r150 160 16 :=
  join (join (join (join (certify bin_150_160) (certify bin_150_161)) (join (certify bin_150_162) (certify bin_150_163))) (join (join (certify bin_150_164) (certify bin_150_165)) (join (certify bin_150_166) (certify bin_150_167)))) (join (join (join (certify bin_150_168) (certify bin_150_169)) (join (certify bin_150_170) (certify bin_150_171))) (join (join (certify bin_150_172) (certify bin_150_173)) (join (certify bin_150_174) (certify bin_150_175))))

end GlobalOptimality.MovingArc.PackedTicks
