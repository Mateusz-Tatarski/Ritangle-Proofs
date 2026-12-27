import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_112 : checkRange .r85 112 1 = true := by decide +kernel
theorem bin_85_113 : checkRange .r85 113 1 = true := by decide +kernel
theorem bin_85_114 : checkRange .r85 114 1 = true := by decide +kernel
theorem bin_85_115 : checkRange .r85 115 1 = true := by decide +kernel
theorem bin_85_116 : checkRange .r85 116 1 = true := by decide +kernel
theorem bin_85_117 : checkRange .r85 117 1 = true := by decide +kernel
theorem bin_85_118 : checkRange .r85 118 1 = true := by decide +kernel
theorem bin_85_119 : checkRange .r85 119 1 = true := by decide +kernel
theorem bin_85_120 : checkRange .r85 120 1 = true := by decide +kernel
theorem bin_85_121 : checkRange .r85 121 1 = true := by decide +kernel
theorem bin_85_122 : checkRange .r85 122 1 = true := by decide +kernel
theorem bin_85_123 : checkRange .r85 123 1 = true := by decide +kernel
theorem bin_85_124 : checkRange .r85 124 1 = true := by decide +kernel
theorem bin_85_125 : checkRange .r85 125 1 = true := by decide +kernel
theorem bin_85_126 : checkRange .r85 126 1 = true := by decide +kernel
theorem bin_85_127 : checkRange .r85 127 1 = true := by decide +kernel

theorem range_85_112 : Certified .r85 112 16 :=
  join (join (join (join (certify bin_85_112) (certify bin_85_113)) (join (certify bin_85_114) (certify bin_85_115))) (join (join (certify bin_85_116) (certify bin_85_117)) (join (certify bin_85_118) (certify bin_85_119)))) (join (join (join (certify bin_85_120) (certify bin_85_121)) (join (certify bin_85_122) (certify bin_85_123))) (join (join (certify bin_85_124) (certify bin_85_125)) (join (certify bin_85_126) (certify bin_85_127))))

end GlobalOptimality.MovingArc.PackedTicks
