import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_0 : checkRange .r85 0 1 = true := by decide +kernel
theorem bin_85_1 : checkRange .r85 1 1 = true := by decide +kernel
theorem bin_85_2 : checkRange .r85 2 1 = true := by decide +kernel
theorem bin_85_3 : checkRange .r85 3 1 = true := by decide +kernel
theorem bin_85_4 : checkRange .r85 4 1 = true := by decide +kernel
theorem bin_85_5 : checkRange .r85 5 1 = true := by decide +kernel
theorem bin_85_6 : checkRange .r85 6 1 = true := by decide +kernel
theorem bin_85_7 : checkRange .r85 7 1 = true := by decide +kernel
theorem bin_85_8 : checkRange .r85 8 1 = true := by decide +kernel
theorem bin_85_9 : checkRange .r85 9 1 = true := by decide +kernel
theorem bin_85_10 : checkRange .r85 10 1 = true := by decide +kernel
theorem bin_85_11 : checkRange .r85 11 1 = true := by decide +kernel
theorem bin_85_12 : checkRange .r85 12 1 = true := by decide +kernel
theorem bin_85_13 : checkRange .r85 13 1 = true := by decide +kernel
theorem bin_85_14 : checkRange .r85 14 1 = true := by decide +kernel
theorem bin_85_15 : checkRange .r85 15 1 = true := by decide +kernel

theorem range_85_0 : Certified .r85 0 16 :=
  join (join (join (join (certify bin_85_0) (certify bin_85_1)) (join (certify bin_85_2) (certify bin_85_3))) (join (join (certify bin_85_4) (certify bin_85_5)) (join (certify bin_85_6) (certify bin_85_7)))) (join (join (join (certify bin_85_8) (certify bin_85_9)) (join (certify bin_85_10) (certify bin_85_11))) (join (join (certify bin_85_12) (certify bin_85_13)) (join (certify bin_85_14) (certify bin_85_15))))

end GlobalOptimality.MovingArc.PackedTicks
