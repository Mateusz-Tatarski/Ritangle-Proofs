import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_48 : checkRange .r75 48 1 = true := by decide +kernel
theorem bin_75_49 : checkRange .r75 49 1 = true := by decide +kernel
theorem bin_75_50 : checkRange .r75 50 1 = true := by decide +kernel
theorem bin_75_51 : checkRange .r75 51 1 = true := by decide +kernel
theorem bin_75_52 : checkRange .r75 52 1 = true := by decide +kernel
theorem bin_75_53 : checkRange .r75 53 1 = true := by decide +kernel
theorem bin_75_54 : checkRange .r75 54 1 = true := by decide +kernel
theorem bin_75_55 : checkRange .r75 55 1 = true := by decide +kernel
theorem bin_75_56 : checkRange .r75 56 1 = true := by decide +kernel
theorem bin_75_57 : checkRange .r75 57 1 = true := by decide +kernel
theorem bin_75_58 : checkRange .r75 58 1 = true := by decide +kernel
theorem bin_75_59 : checkRange .r75 59 1 = true := by decide +kernel
theorem bin_75_60 : checkRange .r75 60 1 = true := by decide +kernel
theorem bin_75_61 : checkRange .r75 61 1 = true := by decide +kernel
theorem bin_75_62 : checkRange .r75 62 1 = true := by decide +kernel
theorem bin_75_63 : checkRange .r75 63 1 = true := by decide +kernel

theorem range_75_48 : Certified .r75 48 16 :=
  join (join (join (join (certify bin_75_48) (certify bin_75_49)) (join (certify bin_75_50) (certify bin_75_51))) (join (join (certify bin_75_52) (certify bin_75_53)) (join (certify bin_75_54) (certify bin_75_55)))) (join (join (join (certify bin_75_56) (certify bin_75_57)) (join (certify bin_75_58) (certify bin_75_59))) (join (join (certify bin_75_60) (certify bin_75_61)) (join (certify bin_75_62) (certify bin_75_63))))

end GlobalOptimality.MovingArc.PackedTicks
