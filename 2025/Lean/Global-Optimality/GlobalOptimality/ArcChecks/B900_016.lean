import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_16 : checkRange .r900 16 1 = true := by decide +kernel
theorem bin_900_17 : checkRange .r900 17 1 = true := by decide +kernel
theorem bin_900_18 : checkRange .r900 18 1 = true := by decide +kernel
theorem bin_900_19 : checkRange .r900 19 1 = true := by decide +kernel
theorem bin_900_20 : checkRange .r900 20 1 = true := by decide +kernel
theorem bin_900_21 : checkRange .r900 21 1 = true := by decide +kernel
theorem bin_900_22 : checkRange .r900 22 1 = true := by decide +kernel
theorem bin_900_23 : checkRange .r900 23 1 = true := by decide +kernel
theorem bin_900_24 : checkRange .r900 24 1 = true := by decide +kernel
theorem bin_900_25 : checkRange .r900 25 1 = true := by decide +kernel
theorem bin_900_26 : checkRange .r900 26 1 = true := by decide +kernel
theorem bin_900_27 : checkRange .r900 27 1 = true := by decide +kernel
theorem bin_900_28 : checkRange .r900 28 1 = true := by decide +kernel
theorem bin_900_29 : checkRange .r900 29 1 = true := by decide +kernel
theorem bin_900_30 : checkRange .r900 30 1 = true := by decide +kernel
theorem bin_900_31 : checkRange .r900 31 1 = true := by decide +kernel

theorem range_900_16 : Certified .r900 16 16 :=
  join (join (join (join (certify bin_900_16) (certify bin_900_17)) (join (certify bin_900_18) (certify bin_900_19))) (join (join (certify bin_900_20) (certify bin_900_21)) (join (certify bin_900_22) (certify bin_900_23)))) (join (join (join (certify bin_900_24) (certify bin_900_25)) (join (certify bin_900_26) (certify bin_900_27))) (join (join (certify bin_900_28) (certify bin_900_29)) (join (certify bin_900_30) (certify bin_900_31))))

end GlobalOptimality.MovingArc.PackedTicks
