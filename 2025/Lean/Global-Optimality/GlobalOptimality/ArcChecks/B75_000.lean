import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_0 : checkRange .r75 0 1 = true := by decide +kernel
theorem bin_75_1 : checkRange .r75 1 1 = true := by decide +kernel
theorem bin_75_2 : checkRange .r75 2 1 = true := by decide +kernel
theorem bin_75_3 : checkRange .r75 3 1 = true := by decide +kernel
theorem bin_75_4 : checkRange .r75 4 1 = true := by decide +kernel
theorem bin_75_5 : checkRange .r75 5 1 = true := by decide +kernel
theorem bin_75_6 : checkRange .r75 6 1 = true := by decide +kernel
theorem bin_75_7 : checkRange .r75 7 1 = true := by decide +kernel
theorem bin_75_8 : checkRange .r75 8 1 = true := by decide +kernel
theorem bin_75_9 : checkRange .r75 9 1 = true := by decide +kernel
theorem bin_75_10 : checkRange .r75 10 1 = true := by decide +kernel
theorem bin_75_11 : checkRange .r75 11 1 = true := by decide +kernel
theorem bin_75_12 : checkRange .r75 12 1 = true := by decide +kernel
theorem bin_75_13 : checkRange .r75 13 1 = true := by decide +kernel
theorem bin_75_14 : checkRange .r75 14 1 = true := by decide +kernel
theorem bin_75_15 : checkRange .r75 15 1 = true := by decide +kernel

theorem range_75_0 : Certified .r75 0 16 :=
  join (join (join (join (certify bin_75_0) (certify bin_75_1)) (join (certify bin_75_2) (certify bin_75_3))) (join (join (certify bin_75_4) (certify bin_75_5)) (join (certify bin_75_6) (certify bin_75_7)))) (join (join (join (certify bin_75_8) (certify bin_75_9)) (join (certify bin_75_10) (certify bin_75_11))) (join (join (certify bin_75_12) (certify bin_75_13)) (join (certify bin_75_14) (certify bin_75_15))))

end GlobalOptimality.MovingArc.PackedTicks
