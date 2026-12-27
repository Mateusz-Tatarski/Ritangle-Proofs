import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_0 : checkRange .r150 0 1 = true := by decide +kernel
theorem bin_150_1 : checkRange .r150 1 1 = true := by decide +kernel
theorem bin_150_2 : checkRange .r150 2 1 = true := by decide +kernel
theorem bin_150_3 : checkRange .r150 3 1 = true := by decide +kernel
theorem bin_150_4 : checkRange .r150 4 1 = true := by decide +kernel
theorem bin_150_5 : checkRange .r150 5 1 = true := by decide +kernel
theorem bin_150_6 : checkRange .r150 6 1 = true := by decide +kernel
theorem bin_150_7 : checkRange .r150 7 1 = true := by decide +kernel
theorem bin_150_8 : checkRange .r150 8 1 = true := by decide +kernel
theorem bin_150_9 : checkRange .r150 9 1 = true := by decide +kernel
theorem bin_150_10 : checkRange .r150 10 1 = true := by decide +kernel
theorem bin_150_11 : checkRange .r150 11 1 = true := by decide +kernel
theorem bin_150_12 : checkRange .r150 12 1 = true := by decide +kernel
theorem bin_150_13 : checkRange .r150 13 1 = true := by decide +kernel
theorem bin_150_14 : checkRange .r150 14 1 = true := by decide +kernel
theorem bin_150_15 : checkRange .r150 15 1 = true := by decide +kernel

theorem range_150_0 : Certified .r150 0 16 :=
  join (join (join (join (certify bin_150_0) (certify bin_150_1)) (join (certify bin_150_2) (certify bin_150_3))) (join (join (certify bin_150_4) (certify bin_150_5)) (join (certify bin_150_6) (certify bin_150_7)))) (join (join (join (certify bin_150_8) (certify bin_150_9)) (join (certify bin_150_10) (certify bin_150_11))) (join (join (certify bin_150_12) (certify bin_150_13)) (join (certify bin_150_14) (certify bin_150_15))))

end GlobalOptimality.MovingArc.PackedTicks
