import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_16 : checkRange .r150 16 1 = true := by decide +kernel
theorem bin_150_17 : checkRange .r150 17 1 = true := by decide +kernel
theorem bin_150_18 : checkRange .r150 18 1 = true := by decide +kernel
theorem bin_150_19 : checkRange .r150 19 1 = true := by decide +kernel
theorem bin_150_20 : checkRange .r150 20 1 = true := by decide +kernel
theorem bin_150_21 : checkRange .r150 21 1 = true := by decide +kernel
theorem bin_150_22 : checkRange .r150 22 1 = true := by decide +kernel
theorem bin_150_23 : checkRange .r150 23 1 = true := by decide +kernel
theorem bin_150_24 : checkRange .r150 24 1 = true := by decide +kernel
theorem bin_150_25 : checkRange .r150 25 1 = true := by decide +kernel
theorem bin_150_26 : checkRange .r150 26 1 = true := by decide +kernel
theorem bin_150_27 : checkRange .r150 27 1 = true := by decide +kernel
theorem bin_150_28 : checkRange .r150 28 1 = true := by decide +kernel
theorem bin_150_29 : checkRange .r150 29 1 = true := by decide +kernel
theorem bin_150_30 : checkRange .r150 30 1 = true := by decide +kernel
theorem bin_150_31 : checkRange .r150 31 1 = true := by decide +kernel

theorem range_150_16 : Certified .r150 16 16 :=
  join (join (join (join (certify bin_150_16) (certify bin_150_17)) (join (certify bin_150_18) (certify bin_150_19))) (join (join (certify bin_150_20) (certify bin_150_21)) (join (certify bin_150_22) (certify bin_150_23)))) (join (join (join (certify bin_150_24) (certify bin_150_25)) (join (certify bin_150_26) (certify bin_150_27))) (join (join (certify bin_150_28) (certify bin_150_29)) (join (certify bin_150_30) (certify bin_150_31))))

end GlobalOptimality.MovingArc.PackedTicks
