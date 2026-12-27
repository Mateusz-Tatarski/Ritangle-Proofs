import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_160 : checkRange .r250 160 1 = true := by decide +kernel
theorem bin_250_161 : checkRange .r250 161 1 = true := by decide +kernel
theorem bin_250_162 : checkRange .r250 162 1 = true := by decide +kernel
theorem bin_250_163 : checkRange .r250 163 1 = true := by decide +kernel
theorem bin_250_164 : checkRange .r250 164 1 = true := by decide +kernel
theorem bin_250_165 : checkRange .r250 165 1 = true := by decide +kernel
theorem bin_250_166 : checkRange .r250 166 1 = true := by decide +kernel
theorem bin_250_167 : checkRange .r250 167 1 = true := by decide +kernel
theorem bin_250_168 : checkRange .r250 168 1 = true := by decide +kernel
theorem bin_250_169 : checkRange .r250 169 1 = true := by decide +kernel
theorem bin_250_170 : checkRange .r250 170 1 = true := by decide +kernel
theorem bin_250_171 : checkRange .r250 171 1 = true := by decide +kernel
theorem bin_250_172 : checkRange .r250 172 1 = true := by decide +kernel
theorem bin_250_173 : checkRange .r250 173 1 = true := by decide +kernel
theorem bin_250_174 : checkRange .r250 174 1 = true := by decide +kernel
theorem bin_250_175 : checkRange .r250 175 1 = true := by decide +kernel

theorem range_250_160 : Certified .r250 160 16 :=
  join (join (join (join (certify bin_250_160) (certify bin_250_161)) (join (certify bin_250_162) (certify bin_250_163))) (join (join (certify bin_250_164) (certify bin_250_165)) (join (certify bin_250_166) (certify bin_250_167)))) (join (join (join (certify bin_250_168) (certify bin_250_169)) (join (certify bin_250_170) (certify bin_250_171))) (join (join (certify bin_250_172) (certify bin_250_173)) (join (certify bin_250_174) (certify bin_250_175))))

end GlobalOptimality.MovingArc.PackedTicks
