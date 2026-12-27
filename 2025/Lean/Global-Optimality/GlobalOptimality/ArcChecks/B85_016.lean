import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_16 : checkRange .r85 16 1 = true := by decide +kernel
theorem bin_85_17 : checkRange .r85 17 1 = true := by decide +kernel
theorem bin_85_18 : checkRange .r85 18 1 = true := by decide +kernel
theorem bin_85_19 : checkRange .r85 19 1 = true := by decide +kernel
theorem bin_85_20 : checkRange .r85 20 1 = true := by decide +kernel
theorem bin_85_21 : checkRange .r85 21 1 = true := by decide +kernel
theorem bin_85_22 : checkRange .r85 22 1 = true := by decide +kernel
theorem bin_85_23 : checkRange .r85 23 1 = true := by decide +kernel
theorem bin_85_24 : checkRange .r85 24 1 = true := by decide +kernel
theorem bin_85_25 : checkRange .r85 25 1 = true := by decide +kernel
theorem bin_85_26 : checkRange .r85 26 1 = true := by decide +kernel
theorem bin_85_27 : checkRange .r85 27 1 = true := by decide +kernel
theorem bin_85_28 : checkRange .r85 28 1 = true := by decide +kernel
theorem bin_85_29 : checkRange .r85 29 1 = true := by decide +kernel
theorem bin_85_30 : checkRange .r85 30 1 = true := by decide +kernel
theorem bin_85_31 : checkRange .r85 31 1 = true := by decide +kernel

theorem range_85_16 : Certified .r85 16 16 :=
  join (join (join (join (certify bin_85_16) (certify bin_85_17)) (join (certify bin_85_18) (certify bin_85_19))) (join (join (certify bin_85_20) (certify bin_85_21)) (join (certify bin_85_22) (certify bin_85_23)))) (join (join (join (certify bin_85_24) (certify bin_85_25)) (join (certify bin_85_26) (certify bin_85_27))) (join (join (certify bin_85_28) (certify bin_85_29)) (join (certify bin_85_30) (certify bin_85_31))))

end GlobalOptimality.MovingArc.PackedTicks
