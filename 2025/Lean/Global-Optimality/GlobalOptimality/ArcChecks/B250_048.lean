import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_48 : checkRange .r250 48 1 = true := by decide +kernel
theorem bin_250_49 : checkRange .r250 49 1 = true := by decide +kernel
theorem bin_250_50 : checkRange .r250 50 1 = true := by decide +kernel
theorem bin_250_51 : checkRange .r250 51 1 = true := by decide +kernel
theorem bin_250_52 : checkRange .r250 52 1 = true := by decide +kernel
theorem bin_250_53 : checkRange .r250 53 1 = true := by decide +kernel
theorem bin_250_54 : checkRange .r250 54 1 = true := by decide +kernel
theorem bin_250_55 : checkRange .r250 55 1 = true := by decide +kernel
theorem bin_250_56 : checkRange .r250 56 1 = true := by decide +kernel
theorem bin_250_57 : checkRange .r250 57 1 = true := by decide +kernel
theorem bin_250_58 : checkRange .r250 58 1 = true := by decide +kernel
theorem bin_250_59 : checkRange .r250 59 1 = true := by decide +kernel
theorem bin_250_60 : checkRange .r250 60 1 = true := by decide +kernel
theorem bin_250_61 : checkRange .r250 61 1 = true := by decide +kernel
theorem bin_250_62 : checkRange .r250 62 1 = true := by decide +kernel
theorem bin_250_63 : checkRange .r250 63 1 = true := by decide +kernel

theorem range_250_48 : Certified .r250 48 16 :=
  join (join (join (join (certify bin_250_48) (certify bin_250_49)) (join (certify bin_250_50) (certify bin_250_51))) (join (join (certify bin_250_52) (certify bin_250_53)) (join (certify bin_250_54) (certify bin_250_55)))) (join (join (join (certify bin_250_56) (certify bin_250_57)) (join (certify bin_250_58) (certify bin_250_59))) (join (join (certify bin_250_60) (certify bin_250_61)) (join (certify bin_250_62) (certify bin_250_63))))

end GlobalOptimality.MovingArc.PackedTicks
