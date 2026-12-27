import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_112 : checkRange .r200 112 1 = true := by decide +kernel
theorem bin_200_113 : checkRange .r200 113 1 = true := by decide +kernel
theorem bin_200_114 : checkRange .r200 114 1 = true := by decide +kernel
theorem bin_200_115 : checkRange .r200 115 1 = true := by decide +kernel
theorem bin_200_116 : checkRange .r200 116 1 = true := by decide +kernel
theorem bin_200_117 : checkRange .r200 117 1 = true := by decide +kernel
theorem bin_200_118 : checkRange .r200 118 1 = true := by decide +kernel
theorem bin_200_119 : checkRange .r200 119 1 = true := by decide +kernel
theorem bin_200_120 : checkRange .r200 120 1 = true := by decide +kernel
theorem bin_200_121 : checkRange .r200 121 1 = true := by decide +kernel
theorem bin_200_122 : checkRange .r200 122 1 = true := by decide +kernel
theorem bin_200_123 : checkRange .r200 123 1 = true := by decide +kernel
theorem bin_200_124 : checkRange .r200 124 1 = true := by decide +kernel
theorem bin_200_125 : checkRange .r200 125 1 = true := by decide +kernel
theorem bin_200_126 : checkRange .r200 126 1 = true := by decide +kernel
theorem bin_200_127 : checkRange .r200 127 1 = true := by decide +kernel

theorem range_200_112 : Certified .r200 112 16 :=
  join (join (join (join (certify bin_200_112) (certify bin_200_113)) (join (certify bin_200_114) (certify bin_200_115))) (join (join (certify bin_200_116) (certify bin_200_117)) (join (certify bin_200_118) (certify bin_200_119)))) (join (join (join (certify bin_200_120) (certify bin_200_121)) (join (certify bin_200_122) (certify bin_200_123))) (join (join (certify bin_200_124) (certify bin_200_125)) (join (certify bin_200_126) (certify bin_200_127))))

end GlobalOptimality.MovingArc.PackedTicks
