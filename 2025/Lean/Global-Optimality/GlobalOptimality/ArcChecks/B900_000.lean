import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_0 : checkRange .r900 0 1 = true := by decide +kernel
theorem bin_900_1 : checkRange .r900 1 1 = true := by decide +kernel
theorem bin_900_2 : checkRange .r900 2 1 = true := by decide +kernel
theorem bin_900_3 : checkRange .r900 3 1 = true := by decide +kernel
theorem bin_900_4 : checkRange .r900 4 1 = true := by decide +kernel
theorem bin_900_5 : checkRange .r900 5 1 = true := by decide +kernel
theorem bin_900_6 : checkRange .r900 6 1 = true := by decide +kernel
theorem bin_900_7 : checkRange .r900 7 1 = true := by decide +kernel
theorem bin_900_8 : checkRange .r900 8 1 = true := by decide +kernel
theorem bin_900_9 : checkRange .r900 9 1 = true := by decide +kernel
theorem bin_900_10 : checkRange .r900 10 1 = true := by decide +kernel
theorem bin_900_11 : checkRange .r900 11 1 = true := by decide +kernel
theorem bin_900_12 : checkRange .r900 12 1 = true := by decide +kernel
theorem bin_900_13 : checkRange .r900 13 1 = true := by decide +kernel
theorem bin_900_14 : checkRange .r900 14 1 = true := by decide +kernel
theorem bin_900_15 : checkRange .r900 15 1 = true := by decide +kernel

theorem range_900_0 : Certified .r900 0 16 :=
  join (join (join (join (certify bin_900_0) (certify bin_900_1)) (join (certify bin_900_2) (certify bin_900_3))) (join (join (certify bin_900_4) (certify bin_900_5)) (join (certify bin_900_6) (certify bin_900_7)))) (join (join (join (certify bin_900_8) (certify bin_900_9)) (join (certify bin_900_10) (certify bin_900_11))) (join (join (certify bin_900_12) (certify bin_900_13)) (join (certify bin_900_14) (certify bin_900_15))))

end GlobalOptimality.MovingArc.PackedTicks
