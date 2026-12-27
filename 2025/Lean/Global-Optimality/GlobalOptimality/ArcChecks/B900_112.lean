import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_112 : checkRange .r900 112 1 = true := by decide +kernel
theorem bin_900_113 : checkRange .r900 113 1 = true := by decide +kernel
theorem bin_900_114 : checkRange .r900 114 1 = true := by decide +kernel
theorem bin_900_115 : checkRange .r900 115 1 = true := by decide +kernel
theorem bin_900_116 : checkRange .r900 116 1 = true := by decide +kernel
theorem bin_900_117 : checkRange .r900 117 1 = true := by decide +kernel
theorem bin_900_118 : checkRange .r900 118 1 = true := by decide +kernel
theorem bin_900_119 : checkRange .r900 119 1 = true := by decide +kernel
theorem bin_900_120 : checkRange .r900 120 1 = true := by decide +kernel
theorem bin_900_121 : checkRange .r900 121 1 = true := by decide +kernel
theorem bin_900_122 : checkRange .r900 122 1 = true := by decide +kernel
theorem bin_900_123 : checkRange .r900 123 1 = true := by decide +kernel
theorem bin_900_124 : checkRange .r900 124 1 = true := by decide +kernel
theorem bin_900_125 : checkRange .r900 125 1 = true := by decide +kernel
theorem bin_900_126 : checkRange .r900 126 1 = true := by decide +kernel
theorem bin_900_127 : checkRange .r900 127 1 = true := by decide +kernel

theorem range_900_112 : Certified .r900 112 16 :=
  join (join (join (join (certify bin_900_112) (certify bin_900_113)) (join (certify bin_900_114) (certify bin_900_115))) (join (join (certify bin_900_116) (certify bin_900_117)) (join (certify bin_900_118) (certify bin_900_119)))) (join (join (join (certify bin_900_120) (certify bin_900_121)) (join (certify bin_900_122) (certify bin_900_123))) (join (join (certify bin_900_124) (certify bin_900_125)) (join (certify bin_900_126) (certify bin_900_127))))

end GlobalOptimality.MovingArc.PackedTicks
