import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_16 : checkRange .r75 16 1 = true := by decide +kernel
theorem bin_75_17 : checkRange .r75 17 1 = true := by decide +kernel
theorem bin_75_18 : checkRange .r75 18 1 = true := by decide +kernel
theorem bin_75_19 : checkRange .r75 19 1 = true := by decide +kernel
theorem bin_75_20 : checkRange .r75 20 1 = true := by decide +kernel
theorem bin_75_21 : checkRange .r75 21 1 = true := by decide +kernel
theorem bin_75_22 : checkRange .r75 22 1 = true := by decide +kernel
theorem bin_75_23 : checkRange .r75 23 1 = true := by decide +kernel
theorem bin_75_24 : checkRange .r75 24 1 = true := by decide +kernel
theorem bin_75_25 : checkRange .r75 25 1 = true := by decide +kernel
theorem bin_75_26 : checkRange .r75 26 1 = true := by decide +kernel
theorem bin_75_27 : checkRange .r75 27 1 = true := by decide +kernel
theorem bin_75_28 : checkRange .r75 28 1 = true := by decide +kernel
theorem bin_75_29 : checkRange .r75 29 1 = true := by decide +kernel
theorem bin_75_30 : checkRange .r75 30 1 = true := by decide +kernel
theorem bin_75_31 : checkRange .r75 31 1 = true := by decide +kernel

theorem range_75_16 : Certified .r75 16 16 :=
  join (join (join (join (certify bin_75_16) (certify bin_75_17)) (join (certify bin_75_18) (certify bin_75_19))) (join (join (certify bin_75_20) (certify bin_75_21)) (join (certify bin_75_22) (certify bin_75_23)))) (join (join (join (certify bin_75_24) (certify bin_75_25)) (join (certify bin_75_26) (certify bin_75_27))) (join (join (certify bin_75_28) (certify bin_75_29)) (join (certify bin_75_30) (certify bin_75_31))))

end GlobalOptimality.MovingArc.PackedTicks
