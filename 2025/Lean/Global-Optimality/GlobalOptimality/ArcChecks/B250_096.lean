import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_96 : checkRange .r250 96 1 = true := by decide +kernel
theorem bin_250_97 : checkRange .r250 97 1 = true := by decide +kernel
theorem bin_250_98 : checkRange .r250 98 1 = true := by decide +kernel
theorem bin_250_99 : checkRange .r250 99 1 = true := by decide +kernel
theorem bin_250_100 : checkRange .r250 100 1 = true := by decide +kernel
theorem bin_250_101 : checkRange .r250 101 1 = true := by decide +kernel
theorem bin_250_102 : checkRange .r250 102 1 = true := by decide +kernel
theorem bin_250_103 : checkRange .r250 103 1 = true := by decide +kernel
theorem bin_250_104 : checkRange .r250 104 1 = true := by decide +kernel
theorem bin_250_105 : checkRange .r250 105 1 = true := by decide +kernel
theorem bin_250_106 : checkRange .r250 106 1 = true := by decide +kernel
theorem bin_250_107 : checkRange .r250 107 1 = true := by decide +kernel
theorem bin_250_108 : checkRange .r250 108 1 = true := by decide +kernel
theorem bin_250_109 : checkRange .r250 109 1 = true := by decide +kernel
theorem bin_250_110 : checkRange .r250 110 1 = true := by decide +kernel
theorem bin_250_111 : checkRange .r250 111 1 = true := by decide +kernel

theorem range_250_96 : Certified .r250 96 16 :=
  join (join (join (join (certify bin_250_96) (certify bin_250_97)) (join (certify bin_250_98) (certify bin_250_99))) (join (join (certify bin_250_100) (certify bin_250_101)) (join (certify bin_250_102) (certify bin_250_103)))) (join (join (join (certify bin_250_104) (certify bin_250_105)) (join (certify bin_250_106) (certify bin_250_107))) (join (join (certify bin_250_108) (certify bin_250_109)) (join (certify bin_250_110) (certify bin_250_111))))

end GlobalOptimality.MovingArc.PackedTicks
