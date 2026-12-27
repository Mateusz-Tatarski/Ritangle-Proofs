import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_32 : checkRange .r150 32 1 = true := by decide +kernel
theorem bin_150_33 : checkRange .r150 33 1 = true := by decide +kernel
theorem bin_150_34 : checkRange .r150 34 1 = true := by decide +kernel
theorem bin_150_35 : checkRange .r150 35 1 = true := by decide +kernel
theorem bin_150_36 : checkRange .r150 36 1 = true := by decide +kernel
theorem bin_150_37 : checkRange .r150 37 1 = true := by decide +kernel
theorem bin_150_38 : checkRange .r150 38 1 = true := by decide +kernel
theorem bin_150_39 : checkRange .r150 39 1 = true := by decide +kernel
theorem bin_150_40 : checkRange .r150 40 1 = true := by decide +kernel
theorem bin_150_41 : checkRange .r150 41 1 = true := by decide +kernel
theorem bin_150_42 : checkRange .r150 42 1 = true := by decide +kernel
theorem bin_150_43 : checkRange .r150 43 1 = true := by decide +kernel
theorem bin_150_44 : checkRange .r150 44 1 = true := by decide +kernel
theorem bin_150_45 : checkRange .r150 45 1 = true := by decide +kernel
theorem bin_150_46 : checkRange .r150 46 1 = true := by decide +kernel
theorem bin_150_47 : checkRange .r150 47 1 = true := by decide +kernel

theorem range_150_32 : Certified .r150 32 16 :=
  join (join (join (join (certify bin_150_32) (certify bin_150_33)) (join (certify bin_150_34) (certify bin_150_35))) (join (join (certify bin_150_36) (certify bin_150_37)) (join (certify bin_150_38) (certify bin_150_39)))) (join (join (join (certify bin_150_40) (certify bin_150_41)) (join (certify bin_150_42) (certify bin_150_43))) (join (join (certify bin_150_44) (certify bin_150_45)) (join (certify bin_150_46) (certify bin_150_47))))

end GlobalOptimality.MovingArc.PackedTicks
