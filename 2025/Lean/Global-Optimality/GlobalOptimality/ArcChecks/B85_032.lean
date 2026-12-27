import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_32 : checkRange .r85 32 1 = true := by decide +kernel
theorem bin_85_33 : checkRange .r85 33 1 = true := by decide +kernel
theorem bin_85_34 : checkRange .r85 34 1 = true := by decide +kernel
theorem bin_85_35 : checkRange .r85 35 1 = true := by decide +kernel
theorem bin_85_36 : checkRange .r85 36 1 = true := by decide +kernel
theorem bin_85_37 : checkRange .r85 37 1 = true := by decide +kernel
theorem bin_85_38 : checkRange .r85 38 1 = true := by decide +kernel
theorem bin_85_39 : checkRange .r85 39 1 = true := by decide +kernel
theorem bin_85_40 : checkRange .r85 40 1 = true := by decide +kernel
theorem bin_85_41 : checkRange .r85 41 1 = true := by decide +kernel
theorem bin_85_42 : checkRange .r85 42 1 = true := by decide +kernel
theorem bin_85_43 : checkRange .r85 43 1 = true := by decide +kernel
theorem bin_85_44 : checkRange .r85 44 1 = true := by decide +kernel
theorem bin_85_45 : checkRange .r85 45 1 = true := by decide +kernel
theorem bin_85_46 : checkRange .r85 46 1 = true := by decide +kernel
theorem bin_85_47 : checkRange .r85 47 1 = true := by decide +kernel

theorem range_85_32 : Certified .r85 32 16 :=
  join (join (join (join (certify bin_85_32) (certify bin_85_33)) (join (certify bin_85_34) (certify bin_85_35))) (join (join (certify bin_85_36) (certify bin_85_37)) (join (certify bin_85_38) (certify bin_85_39)))) (join (join (join (certify bin_85_40) (certify bin_85_41)) (join (certify bin_85_42) (certify bin_85_43))) (join (join (certify bin_85_44) (certify bin_85_45)) (join (certify bin_85_46) (certify bin_85_47))))

end GlobalOptimality.MovingArc.PackedTicks
