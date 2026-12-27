import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_16 : checkRange .r110 16 1 = true := by decide +kernel
theorem bin_110_17 : checkRange .r110 17 1 = true := by decide +kernel
theorem bin_110_18 : checkRange .r110 18 1 = true := by decide +kernel
theorem bin_110_19 : checkRange .r110 19 1 = true := by decide +kernel
theorem bin_110_20 : checkRange .r110 20 1 = true := by decide +kernel
theorem bin_110_21 : checkRange .r110 21 1 = true := by decide +kernel
theorem bin_110_22 : checkRange .r110 22 1 = true := by decide +kernel
theorem bin_110_23 : checkRange .r110 23 1 = true := by decide +kernel
theorem bin_110_24 : checkRange .r110 24 1 = true := by decide +kernel
theorem bin_110_25 : checkRange .r110 25 1 = true := by decide +kernel
theorem bin_110_26 : checkRange .r110 26 1 = true := by decide +kernel
theorem bin_110_27 : checkRange .r110 27 1 = true := by decide +kernel
theorem bin_110_28 : checkRange .r110 28 1 = true := by decide +kernel
theorem bin_110_29 : checkRange .r110 29 1 = true := by decide +kernel
theorem bin_110_30 : checkRange .r110 30 1 = true := by decide +kernel
theorem bin_110_31 : checkRange .r110 31 1 = true := by decide +kernel

theorem range_110_16 : Certified .r110 16 16 :=
  join (join (join (join (certify bin_110_16) (certify bin_110_17)) (join (certify bin_110_18) (certify bin_110_19))) (join (join (certify bin_110_20) (certify bin_110_21)) (join (certify bin_110_22) (certify bin_110_23)))) (join (join (join (certify bin_110_24) (certify bin_110_25)) (join (certify bin_110_26) (certify bin_110_27))) (join (join (certify bin_110_28) (certify bin_110_29)) (join (certify bin_110_30) (certify bin_110_31))))

end GlobalOptimality.MovingArc.PackedTicks
