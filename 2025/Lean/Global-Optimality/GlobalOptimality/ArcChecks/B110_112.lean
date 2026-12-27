import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_112 : checkRange .r110 112 1 = true := by decide +kernel
theorem bin_110_113 : checkRange .r110 113 1 = true := by decide +kernel
theorem bin_110_114 : checkRange .r110 114 1 = true := by decide +kernel
theorem bin_110_115 : checkRange .r110 115 1 = true := by decide +kernel
theorem bin_110_116 : checkRange .r110 116 1 = true := by decide +kernel
theorem bin_110_117 : checkRange .r110 117 1 = true := by decide +kernel
theorem bin_110_118 : checkRange .r110 118 1 = true := by decide +kernel
theorem bin_110_119 : checkRange .r110 119 1 = true := by decide +kernel
theorem bin_110_120 : checkRange .r110 120 1 = true := by decide +kernel
theorem bin_110_121 : checkRange .r110 121 1 = true := by decide +kernel
theorem bin_110_122 : checkRange .r110 122 1 = true := by decide +kernel
theorem bin_110_123 : checkRange .r110 123 1 = true := by decide +kernel
theorem bin_110_124 : checkRange .r110 124 1 = true := by decide +kernel
theorem bin_110_125 : checkRange .r110 125 1 = true := by decide +kernel
theorem bin_110_126 : checkRange .r110 126 1 = true := by decide +kernel
theorem bin_110_127 : checkRange .r110 127 1 = true := by decide +kernel

theorem range_110_112 : Certified .r110 112 16 :=
  join (join (join (join (certify bin_110_112) (certify bin_110_113)) (join (certify bin_110_114) (certify bin_110_115))) (join (join (certify bin_110_116) (certify bin_110_117)) (join (certify bin_110_118) (certify bin_110_119)))) (join (join (join (certify bin_110_120) (certify bin_110_121)) (join (certify bin_110_122) (certify bin_110_123))) (join (join (certify bin_110_124) (certify bin_110_125)) (join (certify bin_110_126) (certify bin_110_127))))

end GlobalOptimality.MovingArc.PackedTicks
