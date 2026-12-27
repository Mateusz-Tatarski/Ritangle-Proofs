import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_112 : checkRange .r250 112 1 = true := by decide +kernel
theorem bin_250_113 : checkRange .r250 113 1 = true := by decide +kernel
theorem bin_250_114 : checkRange .r250 114 1 = true := by decide +kernel
theorem bin_250_115 : checkRange .r250 115 1 = true := by decide +kernel
theorem bin_250_116 : checkRange .r250 116 1 = true := by decide +kernel
theorem bin_250_117 : checkRange .r250 117 1 = true := by decide +kernel
theorem bin_250_118 : checkRange .r250 118 1 = true := by decide +kernel
theorem bin_250_119 : checkRange .r250 119 1 = true := by decide +kernel
theorem bin_250_120 : checkRange .r250 120 1 = true := by decide +kernel
theorem bin_250_121 : checkRange .r250 121 1 = true := by decide +kernel
theorem bin_250_122 : checkRange .r250 122 1 = true := by decide +kernel
theorem bin_250_123 : checkRange .r250 123 1 = true := by decide +kernel
theorem bin_250_124 : checkRange .r250 124 1 = true := by decide +kernel
theorem bin_250_125 : checkRange .r250 125 1 = true := by decide +kernel
theorem bin_250_126 : checkRange .r250 126 1 = true := by decide +kernel
theorem bin_250_127 : checkRange .r250 127 1 = true := by decide +kernel

theorem range_250_112 : Certified .r250 112 16 :=
  join (join (join (join (certify bin_250_112) (certify bin_250_113)) (join (certify bin_250_114) (certify bin_250_115))) (join (join (certify bin_250_116) (certify bin_250_117)) (join (certify bin_250_118) (certify bin_250_119)))) (join (join (join (certify bin_250_120) (certify bin_250_121)) (join (certify bin_250_122) (certify bin_250_123))) (join (join (certify bin_250_124) (certify bin_250_125)) (join (certify bin_250_126) (certify bin_250_127))))

end GlobalOptimality.MovingArc.PackedTicks
