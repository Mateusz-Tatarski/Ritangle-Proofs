import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_96 : checkRange .r200 96 1 = true := by decide +kernel
theorem bin_200_97 : checkRange .r200 97 1 = true := by decide +kernel
theorem bin_200_98 : checkRange .r200 98 1 = true := by decide +kernel
theorem bin_200_99 : checkRange .r200 99 1 = true := by decide +kernel
theorem bin_200_100 : checkRange .r200 100 1 = true := by decide +kernel
theorem bin_200_101 : checkRange .r200 101 1 = true := by decide +kernel
theorem bin_200_102 : checkRange .r200 102 1 = true := by decide +kernel
theorem bin_200_103 : checkRange .r200 103 1 = true := by decide +kernel
theorem bin_200_104 : checkRange .r200 104 1 = true := by decide +kernel
theorem bin_200_105 : checkRange .r200 105 1 = true := by decide +kernel
theorem bin_200_106 : checkRange .r200 106 1 = true := by decide +kernel
theorem bin_200_107 : checkRange .r200 107 1 = true := by decide +kernel
theorem bin_200_108 : checkRange .r200 108 1 = true := by decide +kernel
theorem bin_200_109 : checkRange .r200 109 1 = true := by decide +kernel
theorem bin_200_110 : checkRange .r200 110 1 = true := by decide +kernel
theorem bin_200_111 : checkRange .r200 111 1 = true := by decide +kernel

theorem range_200_96 : Certified .r200 96 16 :=
  join (join (join (join (certify bin_200_96) (certify bin_200_97)) (join (certify bin_200_98) (certify bin_200_99))) (join (join (certify bin_200_100) (certify bin_200_101)) (join (certify bin_200_102) (certify bin_200_103)))) (join (join (join (certify bin_200_104) (certify bin_200_105)) (join (certify bin_200_106) (certify bin_200_107))) (join (join (certify bin_200_108) (certify bin_200_109)) (join (certify bin_200_110) (certify bin_200_111))))

end GlobalOptimality.MovingArc.PackedTicks
