import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_32 : checkRange .r200 32 1 = true := by decide +kernel
theorem bin_200_33 : checkRange .r200 33 1 = true := by decide +kernel
theorem bin_200_34 : checkRange .r200 34 1 = true := by decide +kernel
theorem bin_200_35 : checkRange .r200 35 1 = true := by decide +kernel
theorem bin_200_36 : checkRange .r200 36 1 = true := by decide +kernel
theorem bin_200_37 : checkRange .r200 37 1 = true := by decide +kernel
theorem bin_200_38 : checkRange .r200 38 1 = true := by decide +kernel
theorem bin_200_39 : checkRange .r200 39 1 = true := by decide +kernel
theorem bin_200_40 : checkRange .r200 40 1 = true := by decide +kernel
theorem bin_200_41 : checkRange .r200 41 1 = true := by decide +kernel
theorem bin_200_42 : checkRange .r200 42 1 = true := by decide +kernel
theorem bin_200_43 : checkRange .r200 43 1 = true := by decide +kernel
theorem bin_200_44 : checkRange .r200 44 1 = true := by decide +kernel
theorem bin_200_45 : checkRange .r200 45 1 = true := by decide +kernel
theorem bin_200_46 : checkRange .r200 46 1 = true := by decide +kernel
theorem bin_200_47 : checkRange .r200 47 1 = true := by decide +kernel

theorem range_200_32 : Certified .r200 32 16 :=
  join (join (join (join (certify bin_200_32) (certify bin_200_33)) (join (certify bin_200_34) (certify bin_200_35))) (join (join (certify bin_200_36) (certify bin_200_37)) (join (certify bin_200_38) (certify bin_200_39)))) (join (join (join (certify bin_200_40) (certify bin_200_41)) (join (certify bin_200_42) (certify bin_200_43))) (join (join (certify bin_200_44) (certify bin_200_45)) (join (certify bin_200_46) (certify bin_200_47))))

end GlobalOptimality.MovingArc.PackedTicks
