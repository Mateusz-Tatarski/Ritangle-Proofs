import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_96 : checkRange .r75 96 1 = true := by decide +kernel
theorem bin_75_97 : checkRange .r75 97 1 = true := by decide +kernel
theorem bin_75_98 : checkRange .r75 98 1 = true := by decide +kernel
theorem bin_75_99 : checkRange .r75 99 1 = true := by decide +kernel
theorem bin_75_100 : checkRange .r75 100 1 = true := by decide +kernel
theorem bin_75_101 : checkRange .r75 101 1 = true := by decide +kernel
theorem bin_75_102 : checkRange .r75 102 1 = true := by decide +kernel
theorem bin_75_103 : checkRange .r75 103 1 = true := by decide +kernel
theorem bin_75_104 : checkRange .r75 104 1 = true := by decide +kernel
theorem bin_75_105 : checkRange .r75 105 1 = true := by decide +kernel
theorem bin_75_106 : checkRange .r75 106 1 = true := by decide +kernel
theorem bin_75_107 : checkRange .r75 107 1 = true := by decide +kernel
theorem bin_75_108 : checkRange .r75 108 1 = true := by decide +kernel
theorem bin_75_109 : checkRange .r75 109 1 = true := by decide +kernel
theorem bin_75_110 : checkRange .r75 110 1 = true := by decide +kernel
theorem bin_75_111 : checkRange .r75 111 1 = true := by decide +kernel

theorem range_75_96 : Certified .r75 96 16 :=
  join (join (join (join (certify bin_75_96) (certify bin_75_97)) (join (certify bin_75_98) (certify bin_75_99))) (join (join (certify bin_75_100) (certify bin_75_101)) (join (certify bin_75_102) (certify bin_75_103)))) (join (join (join (certify bin_75_104) (certify bin_75_105)) (join (certify bin_75_106) (certify bin_75_107))) (join (join (certify bin_75_108) (certify bin_75_109)) (join (certify bin_75_110) (certify bin_75_111))))

end GlobalOptimality.MovingArc.PackedTicks
