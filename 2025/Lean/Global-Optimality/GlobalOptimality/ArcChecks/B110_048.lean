import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_48 : checkRange .r110 48 1 = true := by decide +kernel
theorem bin_110_49 : checkRange .r110 49 1 = true := by decide +kernel
theorem bin_110_50 : checkRange .r110 50 1 = true := by decide +kernel
theorem bin_110_51 : checkRange .r110 51 1 = true := by decide +kernel
theorem bin_110_52 : checkRange .r110 52 1 = true := by decide +kernel
theorem bin_110_53 : checkRange .r110 53 1 = true := by decide +kernel
theorem bin_110_54 : checkRange .r110 54 1 = true := by decide +kernel
theorem bin_110_55 : checkRange .r110 55 1 = true := by decide +kernel
theorem bin_110_56 : checkRange .r110 56 1 = true := by decide +kernel
theorem bin_110_57 : checkRange .r110 57 1 = true := by decide +kernel
theorem bin_110_58 : checkRange .r110 58 1 = true := by decide +kernel
theorem bin_110_59 : checkRange .r110 59 1 = true := by decide +kernel
theorem bin_110_60 : checkRange .r110 60 1 = true := by decide +kernel
theorem bin_110_61 : checkRange .r110 61 1 = true := by decide +kernel
theorem bin_110_62 : checkRange .r110 62 1 = true := by decide +kernel
theorem bin_110_63 : checkRange .r110 63 1 = true := by decide +kernel

theorem range_110_48 : Certified .r110 48 16 :=
  join (join (join (join (certify bin_110_48) (certify bin_110_49)) (join (certify bin_110_50) (certify bin_110_51))) (join (join (certify bin_110_52) (certify bin_110_53)) (join (certify bin_110_54) (certify bin_110_55)))) (join (join (join (certify bin_110_56) (certify bin_110_57)) (join (certify bin_110_58) (certify bin_110_59))) (join (join (certify bin_110_60) (certify bin_110_61)) (join (certify bin_110_62) (certify bin_110_63))))

end GlobalOptimality.MovingArc.PackedTicks
