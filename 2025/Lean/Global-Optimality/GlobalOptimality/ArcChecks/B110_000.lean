import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_0 : checkRange .r110 0 1 = true := by decide +kernel
theorem bin_110_1 : checkRange .r110 1 1 = true := by decide +kernel
theorem bin_110_2 : checkRange .r110 2 1 = true := by decide +kernel
theorem bin_110_3 : checkRange .r110 3 1 = true := by decide +kernel
theorem bin_110_4 : checkRange .r110 4 1 = true := by decide +kernel
theorem bin_110_5 : checkRange .r110 5 1 = true := by decide +kernel
theorem bin_110_6 : checkRange .r110 6 1 = true := by decide +kernel
theorem bin_110_7 : checkRange .r110 7 1 = true := by decide +kernel
theorem bin_110_8 : checkRange .r110 8 1 = true := by decide +kernel
theorem bin_110_9 : checkRange .r110 9 1 = true := by decide +kernel
theorem bin_110_10 : checkRange .r110 10 1 = true := by decide +kernel
theorem bin_110_11 : checkRange .r110 11 1 = true := by decide +kernel
theorem bin_110_12 : checkRange .r110 12 1 = true := by decide +kernel
theorem bin_110_13 : checkRange .r110 13 1 = true := by decide +kernel
theorem bin_110_14 : checkRange .r110 14 1 = true := by decide +kernel
theorem bin_110_15 : checkRange .r110 15 1 = true := by decide +kernel

theorem range_110_0 : Certified .r110 0 16 :=
  join (join (join (join (certify bin_110_0) (certify bin_110_1)) (join (certify bin_110_2) (certify bin_110_3))) (join (join (certify bin_110_4) (certify bin_110_5)) (join (certify bin_110_6) (certify bin_110_7)))) (join (join (join (certify bin_110_8) (certify bin_110_9)) (join (certify bin_110_10) (certify bin_110_11))) (join (join (certify bin_110_12) (certify bin_110_13)) (join (certify bin_110_14) (certify bin_110_15))))

end GlobalOptimality.MovingArc.PackedTicks
