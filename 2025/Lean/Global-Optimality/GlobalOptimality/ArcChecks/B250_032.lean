import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_32 : checkRange .r250 32 1 = true := by decide +kernel
theorem bin_250_33 : checkRange .r250 33 1 = true := by decide +kernel
theorem bin_250_34 : checkRange .r250 34 1 = true := by decide +kernel
theorem bin_250_35 : checkRange .r250 35 1 = true := by decide +kernel
theorem bin_250_36 : checkRange .r250 36 1 = true := by decide +kernel
theorem bin_250_37 : checkRange .r250 37 1 = true := by decide +kernel
theorem bin_250_38 : checkRange .r250 38 1 = true := by decide +kernel
theorem bin_250_39 : checkRange .r250 39 1 = true := by decide +kernel
theorem bin_250_40 : checkRange .r250 40 1 = true := by decide +kernel
theorem bin_250_41 : checkRange .r250 41 1 = true := by decide +kernel
theorem bin_250_42 : checkRange .r250 42 1 = true := by decide +kernel
theorem bin_250_43 : checkRange .r250 43 1 = true := by decide +kernel
theorem bin_250_44 : checkRange .r250 44 1 = true := by decide +kernel
theorem bin_250_45 : checkRange .r250 45 1 = true := by decide +kernel
theorem bin_250_46 : checkRange .r250 46 1 = true := by decide +kernel
theorem bin_250_47 : checkRange .r250 47 1 = true := by decide +kernel

theorem range_250_32 : Certified .r250 32 16 :=
  join (join (join (join (certify bin_250_32) (certify bin_250_33)) (join (certify bin_250_34) (certify bin_250_35))) (join (join (certify bin_250_36) (certify bin_250_37)) (join (certify bin_250_38) (certify bin_250_39)))) (join (join (join (certify bin_250_40) (certify bin_250_41)) (join (certify bin_250_42) (certify bin_250_43))) (join (join (certify bin_250_44) (certify bin_250_45)) (join (certify bin_250_46) (certify bin_250_47))))

end GlobalOptimality.MovingArc.PackedTicks
