import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_96 : checkRange .r150 96 1 = true := by decide +kernel
theorem bin_150_97 : checkRange .r150 97 1 = true := by decide +kernel
theorem bin_150_98 : checkRange .r150 98 1 = true := by decide +kernel
theorem bin_150_99 : checkRange .r150 99 1 = true := by decide +kernel
theorem bin_150_100 : checkRange .r150 100 1 = true := by decide +kernel
theorem bin_150_101 : checkRange .r150 101 1 = true := by decide +kernel
theorem bin_150_102 : checkRange .r150 102 1 = true := by decide +kernel
theorem bin_150_103 : checkRange .r150 103 1 = true := by decide +kernel
theorem bin_150_104 : checkRange .r150 104 1 = true := by decide +kernel
theorem bin_150_105 : checkRange .r150 105 1 = true := by decide +kernel
theorem bin_150_106 : checkRange .r150 106 1 = true := by decide +kernel
theorem bin_150_107 : checkRange .r150 107 1 = true := by decide +kernel
theorem bin_150_108 : checkRange .r150 108 1 = true := by decide +kernel
theorem bin_150_109 : checkRange .r150 109 1 = true := by decide +kernel
theorem bin_150_110 : checkRange .r150 110 1 = true := by decide +kernel
theorem bin_150_111 : checkRange .r150 111 1 = true := by decide +kernel

theorem range_150_96 : Certified .r150 96 16 :=
  join (join (join (join (certify bin_150_96) (certify bin_150_97)) (join (certify bin_150_98) (certify bin_150_99))) (join (join (certify bin_150_100) (certify bin_150_101)) (join (certify bin_150_102) (certify bin_150_103)))) (join (join (join (certify bin_150_104) (certify bin_150_105)) (join (certify bin_150_106) (certify bin_150_107))) (join (join (certify bin_150_108) (certify bin_150_109)) (join (certify bin_150_110) (certify bin_150_111))))

end GlobalOptimality.MovingArc.PackedTicks
