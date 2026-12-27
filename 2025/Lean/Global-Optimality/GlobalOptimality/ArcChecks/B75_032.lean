import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_32 : checkRange .r75 32 1 = true := by decide +kernel
theorem bin_75_33 : checkRange .r75 33 1 = true := by decide +kernel
theorem bin_75_34 : checkRange .r75 34 1 = true := by decide +kernel
theorem bin_75_35 : checkRange .r75 35 1 = true := by decide +kernel
theorem bin_75_36 : checkRange .r75 36 1 = true := by decide +kernel
theorem bin_75_37 : checkRange .r75 37 1 = true := by decide +kernel
theorem bin_75_38 : checkRange .r75 38 1 = true := by decide +kernel
theorem bin_75_39 : checkRange .r75 39 1 = true := by decide +kernel
theorem bin_75_40 : checkRange .r75 40 1 = true := by decide +kernel
theorem bin_75_41 : checkRange .r75 41 1 = true := by decide +kernel
theorem bin_75_42 : checkRange .r75 42 1 = true := by decide +kernel
theorem bin_75_43 : checkRange .r75 43 1 = true := by decide +kernel
theorem bin_75_44 : checkRange .r75 44 1 = true := by decide +kernel
theorem bin_75_45 : checkRange .r75 45 1 = true := by decide +kernel
theorem bin_75_46 : checkRange .r75 46 1 = true := by decide +kernel
theorem bin_75_47 : checkRange .r75 47 1 = true := by decide +kernel

theorem range_75_32 : Certified .r75 32 16 :=
  join (join (join (join (certify bin_75_32) (certify bin_75_33)) (join (certify bin_75_34) (certify bin_75_35))) (join (join (certify bin_75_36) (certify bin_75_37)) (join (certify bin_75_38) (certify bin_75_39)))) (join (join (join (certify bin_75_40) (certify bin_75_41)) (join (certify bin_75_42) (certify bin_75_43))) (join (join (certify bin_75_44) (certify bin_75_45)) (join (certify bin_75_46) (certify bin_75_47))))

end GlobalOptimality.MovingArc.PackedTicks
