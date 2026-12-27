import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_0 : checkRange .r200 0 1 = true := by decide +kernel
theorem bin_200_1 : checkRange .r200 1 1 = true := by decide +kernel
theorem bin_200_2 : checkRange .r200 2 1 = true := by decide +kernel
theorem bin_200_3 : checkRange .r200 3 1 = true := by decide +kernel
theorem bin_200_4 : checkRange .r200 4 1 = true := by decide +kernel
theorem bin_200_5 : checkRange .r200 5 1 = true := by decide +kernel
theorem bin_200_6 : checkRange .r200 6 1 = true := by decide +kernel
theorem bin_200_7 : checkRange .r200 7 1 = true := by decide +kernel
theorem bin_200_8 : checkRange .r200 8 1 = true := by decide +kernel
theorem bin_200_9 : checkRange .r200 9 1 = true := by decide +kernel
theorem bin_200_10 : checkRange .r200 10 1 = true := by decide +kernel
theorem bin_200_11 : checkRange .r200 11 1 = true := by decide +kernel
theorem bin_200_12 : checkRange .r200 12 1 = true := by decide +kernel
theorem bin_200_13 : checkRange .r200 13 1 = true := by decide +kernel
theorem bin_200_14 : checkRange .r200 14 1 = true := by decide +kernel
theorem bin_200_15 : checkRange .r200 15 1 = true := by decide +kernel

theorem range_200_0 : Certified .r200 0 16 :=
  join (join (join (join (certify bin_200_0) (certify bin_200_1)) (join (certify bin_200_2) (certify bin_200_3))) (join (join (certify bin_200_4) (certify bin_200_5)) (join (certify bin_200_6) (certify bin_200_7)))) (join (join (join (certify bin_200_8) (certify bin_200_9)) (join (certify bin_200_10) (certify bin_200_11))) (join (join (certify bin_200_12) (certify bin_200_13)) (join (certify bin_200_14) (certify bin_200_15))))

end GlobalOptimality.MovingArc.PackedTicks
