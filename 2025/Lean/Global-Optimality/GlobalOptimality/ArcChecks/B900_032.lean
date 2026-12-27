import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_32 : checkRange .r900 32 1 = true := by decide +kernel
theorem bin_900_33 : checkRange .r900 33 1 = true := by decide +kernel
theorem bin_900_34 : checkRange .r900 34 1 = true := by decide +kernel
theorem bin_900_35 : checkRange .r900 35 1 = true := by decide +kernel
theorem bin_900_36 : checkRange .r900 36 1 = true := by decide +kernel
theorem bin_900_37 : checkRange .r900 37 1 = true := by decide +kernel
theorem bin_900_38 : checkRange .r900 38 1 = true := by decide +kernel
theorem bin_900_39 : checkRange .r900 39 1 = true := by decide +kernel
theorem bin_900_40 : checkRange .r900 40 1 = true := by decide +kernel
theorem bin_900_41 : checkRange .r900 41 1 = true := by decide +kernel
theorem bin_900_42 : checkRange .r900 42 1 = true := by decide +kernel
theorem bin_900_43 : checkRange .r900 43 1 = true := by decide +kernel
theorem bin_900_44 : checkRange .r900 44 1 = true := by decide +kernel
theorem bin_900_45 : checkRange .r900 45 1 = true := by decide +kernel
theorem bin_900_46 : checkRange .r900 46 1 = true := by decide +kernel
theorem bin_900_47 : checkRange .r900 47 1 = true := by decide +kernel

theorem range_900_32 : Certified .r900 32 16 :=
  join (join (join (join (certify bin_900_32) (certify bin_900_33)) (join (certify bin_900_34) (certify bin_900_35))) (join (join (certify bin_900_36) (certify bin_900_37)) (join (certify bin_900_38) (certify bin_900_39)))) (join (join (join (certify bin_900_40) (certify bin_900_41)) (join (certify bin_900_42) (certify bin_900_43))) (join (join (certify bin_900_44) (certify bin_900_45)) (join (certify bin_900_46) (certify bin_900_47))))

end GlobalOptimality.MovingArc.PackedTicks
