import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_96 : checkRange .r110 96 1 = true := by decide +kernel
theorem bin_110_97 : checkRange .r110 97 1 = true := by decide +kernel
theorem bin_110_98 : checkRange .r110 98 1 = true := by decide +kernel
theorem bin_110_99 : checkRange .r110 99 1 = true := by decide +kernel
theorem bin_110_100 : checkRange .r110 100 1 = true := by decide +kernel
theorem bin_110_101 : checkRange .r110 101 1 = true := by decide +kernel
theorem bin_110_102 : checkRange .r110 102 1 = true := by decide +kernel
theorem bin_110_103 : checkRange .r110 103 1 = true := by decide +kernel
theorem bin_110_104 : checkRange .r110 104 1 = true := by decide +kernel
theorem bin_110_105 : checkRange .r110 105 1 = true := by decide +kernel
theorem bin_110_106 : checkRange .r110 106 1 = true := by decide +kernel
theorem bin_110_107 : checkRange .r110 107 1 = true := by decide +kernel
theorem bin_110_108 : checkRange .r110 108 1 = true := by decide +kernel
theorem bin_110_109 : checkRange .r110 109 1 = true := by decide +kernel
theorem bin_110_110 : checkRange .r110 110 1 = true := by decide +kernel
theorem bin_110_111 : checkRange .r110 111 1 = true := by decide +kernel

theorem range_110_96 : Certified .r110 96 16 :=
  join (join (join (join (certify bin_110_96) (certify bin_110_97)) (join (certify bin_110_98) (certify bin_110_99))) (join (join (certify bin_110_100) (certify bin_110_101)) (join (certify bin_110_102) (certify bin_110_103)))) (join (join (join (certify bin_110_104) (certify bin_110_105)) (join (certify bin_110_106) (certify bin_110_107))) (join (join (certify bin_110_108) (certify bin_110_109)) (join (certify bin_110_110) (certify bin_110_111))))

end GlobalOptimality.MovingArc.PackedTicks
