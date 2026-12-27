import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_96 : checkRange .r900 96 1 = true := by decide +kernel
theorem bin_900_97 : checkRange .r900 97 1 = true := by decide +kernel
theorem bin_900_98 : checkRange .r900 98 1 = true := by decide +kernel
theorem bin_900_99 : checkRange .r900 99 1 = true := by decide +kernel
theorem bin_900_100 : checkRange .r900 100 1 = true := by decide +kernel
theorem bin_900_101 : checkRange .r900 101 1 = true := by decide +kernel
theorem bin_900_102 : checkRange .r900 102 1 = true := by decide +kernel
theorem bin_900_103 : checkRange .r900 103 1 = true := by decide +kernel
theorem bin_900_104 : checkRange .r900 104 1 = true := by decide +kernel
theorem bin_900_105 : checkRange .r900 105 1 = true := by decide +kernel
theorem bin_900_106 : checkRange .r900 106 1 = true := by decide +kernel
theorem bin_900_107 : checkRange .r900 107 1 = true := by decide +kernel
theorem bin_900_108 : checkRange .r900 108 1 = true := by decide +kernel
theorem bin_900_109 : checkRange .r900 109 1 = true := by decide +kernel
theorem bin_900_110 : checkRange .r900 110 1 = true := by decide +kernel
theorem bin_900_111 : checkRange .r900 111 1 = true := by decide +kernel

theorem range_900_96 : Certified .r900 96 16 :=
  join (join (join (join (certify bin_900_96) (certify bin_900_97)) (join (certify bin_900_98) (certify bin_900_99))) (join (join (certify bin_900_100) (certify bin_900_101)) (join (certify bin_900_102) (certify bin_900_103)))) (join (join (join (certify bin_900_104) (certify bin_900_105)) (join (certify bin_900_106) (certify bin_900_107))) (join (join (certify bin_900_108) (certify bin_900_109)) (join (certify bin_900_110) (certify bin_900_111))))

end GlobalOptimality.MovingArc.PackedTicks
