import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_160 : checkRange .r110 160 1 = true := by decide +kernel
theorem bin_110_161 : checkRange .r110 161 1 = true := by decide +kernel
theorem bin_110_162 : checkRange .r110 162 1 = true := by decide +kernel
theorem bin_110_163 : checkRange .r110 163 1 = true := by decide +kernel
theorem bin_110_164 : checkRange .r110 164 1 = true := by decide +kernel
theorem bin_110_165 : checkRange .r110 165 1 = true := by decide +kernel
theorem bin_110_166 : checkRange .r110 166 1 = true := by decide +kernel
theorem bin_110_167 : checkRange .r110 167 1 = true := by decide +kernel
theorem bin_110_168 : checkRange .r110 168 1 = true := by decide +kernel
theorem bin_110_169 : checkRange .r110 169 1 = true := by decide +kernel
theorem bin_110_170 : checkRange .r110 170 1 = true := by decide +kernel
theorem bin_110_171 : checkRange .r110 171 1 = true := by decide +kernel
theorem bin_110_172 : checkRange .r110 172 1 = true := by decide +kernel
theorem bin_110_173 : checkRange .r110 173 1 = true := by decide +kernel
theorem bin_110_174 : checkRange .r110 174 1 = true := by decide +kernel
theorem bin_110_175 : checkRange .r110 175 1 = true := by decide +kernel

theorem range_110_160 : Certified .r110 160 16 :=
  join (join (join (join (certify bin_110_160) (certify bin_110_161)) (join (certify bin_110_162) (certify bin_110_163))) (join (join (certify bin_110_164) (certify bin_110_165)) (join (certify bin_110_166) (certify bin_110_167)))) (join (join (join (certify bin_110_168) (certify bin_110_169)) (join (certify bin_110_170) (certify bin_110_171))) (join (join (certify bin_110_172) (certify bin_110_173)) (join (certify bin_110_174) (certify bin_110_175))))

end GlobalOptimality.MovingArc.PackedTicks
