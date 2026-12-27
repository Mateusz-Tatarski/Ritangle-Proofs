import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_0 : checkRange .r250 0 1 = true := by decide +kernel
theorem bin_250_1 : checkRange .r250 1 1 = true := by decide +kernel
theorem bin_250_2 : checkRange .r250 2 1 = true := by decide +kernel
theorem bin_250_3 : checkRange .r250 3 1 = true := by decide +kernel
theorem bin_250_4 : checkRange .r250 4 1 = true := by decide +kernel
theorem bin_250_5 : checkRange .r250 5 1 = true := by decide +kernel
theorem bin_250_6 : checkRange .r250 6 1 = true := by decide +kernel
theorem bin_250_7 : checkRange .r250 7 1 = true := by decide +kernel
theorem bin_250_8 : checkRange .r250 8 1 = true := by decide +kernel
theorem bin_250_9 : checkRange .r250 9 1 = true := by decide +kernel
theorem bin_250_10 : checkRange .r250 10 1 = true := by decide +kernel
theorem bin_250_11 : checkRange .r250 11 1 = true := by decide +kernel
theorem bin_250_12 : checkRange .r250 12 1 = true := by decide +kernel
theorem bin_250_13 : checkRange .r250 13 1 = true := by decide +kernel
theorem bin_250_14 : checkRange .r250 14 1 = true := by decide +kernel
theorem bin_250_15 : checkRange .r250 15 1 = true := by decide +kernel

theorem range_250_0 : Certified .r250 0 16 :=
  join (join (join (join (certify bin_250_0) (certify bin_250_1)) (join (certify bin_250_2) (certify bin_250_3))) (join (join (certify bin_250_4) (certify bin_250_5)) (join (certify bin_250_6) (certify bin_250_7)))) (join (join (join (certify bin_250_8) (certify bin_250_9)) (join (certify bin_250_10) (certify bin_250_11))) (join (join (certify bin_250_12) (certify bin_250_13)) (join (certify bin_250_14) (certify bin_250_15))))

end GlobalOptimality.MovingArc.PackedTicks
