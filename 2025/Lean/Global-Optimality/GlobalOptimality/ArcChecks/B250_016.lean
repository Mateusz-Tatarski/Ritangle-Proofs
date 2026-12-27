import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_16 : checkRange .r250 16 1 = true := by decide +kernel
theorem bin_250_17 : checkRange .r250 17 1 = true := by decide +kernel
theorem bin_250_18 : checkRange .r250 18 1 = true := by decide +kernel
theorem bin_250_19 : checkRange .r250 19 1 = true := by decide +kernel
theorem bin_250_20 : checkRange .r250 20 1 = true := by decide +kernel
theorem bin_250_21 : checkRange .r250 21 1 = true := by decide +kernel
theorem bin_250_22 : checkRange .r250 22 1 = true := by decide +kernel
theorem bin_250_23 : checkRange .r250 23 1 = true := by decide +kernel
theorem bin_250_24 : checkRange .r250 24 1 = true := by decide +kernel
theorem bin_250_25 : checkRange .r250 25 1 = true := by decide +kernel
theorem bin_250_26 : checkRange .r250 26 1 = true := by decide +kernel
theorem bin_250_27 : checkRange .r250 27 1 = true := by decide +kernel
theorem bin_250_28 : checkRange .r250 28 1 = true := by decide +kernel
theorem bin_250_29 : checkRange .r250 29 1 = true := by decide +kernel
theorem bin_250_30 : checkRange .r250 30 1 = true := by decide +kernel
theorem bin_250_31 : checkRange .r250 31 1 = true := by decide +kernel

theorem range_250_16 : Certified .r250 16 16 :=
  join (join (join (join (certify bin_250_16) (certify bin_250_17)) (join (certify bin_250_18) (certify bin_250_19))) (join (join (certify bin_250_20) (certify bin_250_21)) (join (certify bin_250_22) (certify bin_250_23)))) (join (join (join (certify bin_250_24) (certify bin_250_25)) (join (certify bin_250_26) (certify bin_250_27))) (join (join (certify bin_250_28) (certify bin_250_29)) (join (certify bin_250_30) (certify bin_250_31))))

end GlobalOptimality.MovingArc.PackedTicks
