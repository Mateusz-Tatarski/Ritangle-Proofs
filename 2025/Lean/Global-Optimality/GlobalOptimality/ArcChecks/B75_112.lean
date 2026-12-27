import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_112 : checkRange .r75 112 1 = true := by decide +kernel
theorem bin_75_113 : checkRange .r75 113 1 = true := by decide +kernel
theorem bin_75_114 : checkRange .r75 114 1 = true := by decide +kernel
theorem bin_75_115 : checkRange .r75 115 1 = true := by decide +kernel
theorem bin_75_116 : checkRange .r75 116 1 = true := by decide +kernel
theorem bin_75_117 : checkRange .r75 117 1 = true := by decide +kernel
theorem bin_75_118 : checkRange .r75 118 1 = true := by decide +kernel
theorem bin_75_119 : checkRange .r75 119 1 = true := by decide +kernel
theorem bin_75_120 : checkRange .r75 120 1 = true := by decide +kernel
theorem bin_75_121 : checkRange .r75 121 1 = true := by decide +kernel
theorem bin_75_122 : checkRange .r75 122 1 = true := by decide +kernel
theorem bin_75_123 : checkRange .r75 123 1 = true := by decide +kernel
theorem bin_75_124 : checkRange .r75 124 1 = true := by decide +kernel
theorem bin_75_125 : checkRange .r75 125 1 = true := by decide +kernel
theorem bin_75_126 : checkRange .r75 126 1 = true := by decide +kernel
theorem bin_75_127 : checkRange .r75 127 1 = true := by decide +kernel

theorem range_75_112 : Certified .r75 112 16 :=
  join (join (join (join (certify bin_75_112) (certify bin_75_113)) (join (certify bin_75_114) (certify bin_75_115))) (join (join (certify bin_75_116) (certify bin_75_117)) (join (certify bin_75_118) (certify bin_75_119)))) (join (join (join (certify bin_75_120) (certify bin_75_121)) (join (certify bin_75_122) (certify bin_75_123))) (join (join (certify bin_75_124) (certify bin_75_125)) (join (certify bin_75_126) (certify bin_75_127))))

end GlobalOptimality.MovingArc.PackedTicks
