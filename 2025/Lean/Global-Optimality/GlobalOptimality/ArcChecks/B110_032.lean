import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_32 : checkRange .r110 32 1 = true := by decide +kernel
theorem bin_110_33 : checkRange .r110 33 1 = true := by decide +kernel
theorem bin_110_34 : checkRange .r110 34 1 = true := by decide +kernel
theorem bin_110_35 : checkRange .r110 35 1 = true := by decide +kernel
theorem bin_110_36 : checkRange .r110 36 1 = true := by decide +kernel
theorem bin_110_37 : checkRange .r110 37 1 = true := by decide +kernel
theorem bin_110_38 : checkRange .r110 38 1 = true := by decide +kernel
theorem bin_110_39 : checkRange .r110 39 1 = true := by decide +kernel
theorem bin_110_40 : checkRange .r110 40 1 = true := by decide +kernel
theorem bin_110_41 : checkRange .r110 41 1 = true := by decide +kernel
theorem bin_110_42 : checkRange .r110 42 1 = true := by decide +kernel
theorem bin_110_43 : checkRange .r110 43 1 = true := by decide +kernel
theorem bin_110_44 : checkRange .r110 44 1 = true := by decide +kernel
theorem bin_110_45 : checkRange .r110 45 1 = true := by decide +kernel
theorem bin_110_46 : checkRange .r110 46 1 = true := by decide +kernel
theorem bin_110_47 : checkRange .r110 47 1 = true := by decide +kernel

theorem range_110_32 : Certified .r110 32 16 :=
  join (join (join (join (certify bin_110_32) (certify bin_110_33)) (join (certify bin_110_34) (certify bin_110_35))) (join (join (certify bin_110_36) (certify bin_110_37)) (join (certify bin_110_38) (certify bin_110_39)))) (join (join (join (certify bin_110_40) (certify bin_110_41)) (join (certify bin_110_42) (certify bin_110_43))) (join (join (certify bin_110_44) (certify bin_110_45)) (join (certify bin_110_46) (certify bin_110_47))))

end GlobalOptimality.MovingArc.PackedTicks
