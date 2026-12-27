import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_112 : checkRange .r150 112 1 = true := by decide +kernel
theorem bin_150_113 : checkRange .r150 113 1 = true := by decide +kernel
theorem bin_150_114 : checkRange .r150 114 1 = true := by decide +kernel
theorem bin_150_115 : checkRange .r150 115 1 = true := by decide +kernel
theorem bin_150_116 : checkRange .r150 116 1 = true := by decide +kernel
theorem bin_150_117 : checkRange .r150 117 1 = true := by decide +kernel
theorem bin_150_118 : checkRange .r150 118 1 = true := by decide +kernel
theorem bin_150_119 : checkRange .r150 119 1 = true := by decide +kernel
theorem bin_150_120 : checkRange .r150 120 1 = true := by decide +kernel
theorem bin_150_121 : checkRange .r150 121 1 = true := by decide +kernel
theorem bin_150_122 : checkRange .r150 122 1 = true := by decide +kernel
theorem bin_150_123 : checkRange .r150 123 1 = true := by decide +kernel
theorem bin_150_124 : checkRange .r150 124 1 = true := by decide +kernel
theorem bin_150_125 : checkRange .r150 125 1 = true := by decide +kernel
theorem bin_150_126 : checkRange .r150 126 1 = true := by decide +kernel
theorem bin_150_127 : checkRange .r150 127 1 = true := by decide +kernel

theorem range_150_112 : Certified .r150 112 16 :=
  join (join (join (join (certify bin_150_112) (certify bin_150_113)) (join (certify bin_150_114) (certify bin_150_115))) (join (join (certify bin_150_116) (certify bin_150_117)) (join (certify bin_150_118) (certify bin_150_119)))) (join (join (join (certify bin_150_120) (certify bin_150_121)) (join (certify bin_150_122) (certify bin_150_123))) (join (join (certify bin_150_124) (certify bin_150_125)) (join (certify bin_150_126) (certify bin_150_127))))

end GlobalOptimality.MovingArc.PackedTicks
