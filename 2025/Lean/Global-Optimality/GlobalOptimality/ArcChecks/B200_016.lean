import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_16 : checkRange .r200 16 1 = true := by decide +kernel
theorem bin_200_17 : checkRange .r200 17 1 = true := by decide +kernel
theorem bin_200_18 : checkRange .r200 18 1 = true := by decide +kernel
theorem bin_200_19 : checkRange .r200 19 1 = true := by decide +kernel
theorem bin_200_20 : checkRange .r200 20 1 = true := by decide +kernel
theorem bin_200_21 : checkRange .r200 21 1 = true := by decide +kernel
theorem bin_200_22 : checkRange .r200 22 1 = true := by decide +kernel
theorem bin_200_23 : checkRange .r200 23 1 = true := by decide +kernel
theorem bin_200_24 : checkRange .r200 24 1 = true := by decide +kernel
theorem bin_200_25 : checkRange .r200 25 1 = true := by decide +kernel
theorem bin_200_26 : checkRange .r200 26 1 = true := by decide +kernel
theorem bin_200_27 : checkRange .r200 27 1 = true := by decide +kernel
theorem bin_200_28 : checkRange .r200 28 1 = true := by decide +kernel
theorem bin_200_29 : checkRange .r200 29 1 = true := by decide +kernel
theorem bin_200_30 : checkRange .r200 30 1 = true := by decide +kernel
theorem bin_200_31 : checkRange .r200 31 1 = true := by decide +kernel

theorem range_200_16 : Certified .r200 16 16 :=
  join (join (join (join (certify bin_200_16) (certify bin_200_17)) (join (certify bin_200_18) (certify bin_200_19))) (join (join (certify bin_200_20) (certify bin_200_21)) (join (certify bin_200_22) (certify bin_200_23)))) (join (join (join (certify bin_200_24) (certify bin_200_25)) (join (certify bin_200_26) (certify bin_200_27))) (join (join (certify bin_200_28) (certify bin_200_29)) (join (certify bin_200_30) (certify bin_200_31))))

end GlobalOptimality.MovingArc.PackedTicks
