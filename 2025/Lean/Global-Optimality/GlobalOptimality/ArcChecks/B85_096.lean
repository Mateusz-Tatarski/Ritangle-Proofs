import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_96 : checkRange .r85 96 1 = true := by decide +kernel
theorem bin_85_97 : checkRange .r85 97 1 = true := by decide +kernel
theorem bin_85_98 : checkRange .r85 98 1 = true := by decide +kernel
theorem bin_85_99 : checkRange .r85 99 1 = true := by decide +kernel
theorem bin_85_100 : checkRange .r85 100 1 = true := by decide +kernel
theorem bin_85_101 : checkRange .r85 101 1 = true := by decide +kernel
theorem bin_85_102 : checkRange .r85 102 1 = true := by decide +kernel
theorem bin_85_103 : checkRange .r85 103 1 = true := by decide +kernel
theorem bin_85_104 : checkRange .r85 104 1 = true := by decide +kernel
theorem bin_85_105 : checkRange .r85 105 1 = true := by decide +kernel
theorem bin_85_106 : checkRange .r85 106 1 = true := by decide +kernel
theorem bin_85_107 : checkRange .r85 107 1 = true := by decide +kernel
theorem bin_85_108 : checkRange .r85 108 1 = true := by decide +kernel
theorem bin_85_109 : checkRange .r85 109 1 = true := by decide +kernel
theorem bin_85_110 : checkRange .r85 110 1 = true := by decide +kernel
theorem bin_85_111 : checkRange .r85 111 1 = true := by decide +kernel

theorem range_85_96 : Certified .r85 96 16 :=
  join (join (join (join (certify bin_85_96) (certify bin_85_97)) (join (certify bin_85_98) (certify bin_85_99))) (join (join (certify bin_85_100) (certify bin_85_101)) (join (certify bin_85_102) (certify bin_85_103)))) (join (join (join (certify bin_85_104) (certify bin_85_105)) (join (certify bin_85_106) (certify bin_85_107))) (join (join (certify bin_85_108) (certify bin_85_109)) (join (certify bin_85_110) (certify bin_85_111))))

end GlobalOptimality.MovingArc.PackedTicks
