import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_48 : checkRange .r900 48 1 = true := by decide +kernel
theorem bin_900_49 : checkRange .r900 49 1 = true := by decide +kernel
theorem bin_900_50 : checkRange .r900 50 1 = true := by decide +kernel
theorem bin_900_51 : checkRange .r900 51 1 = true := by decide +kernel
theorem bin_900_52 : checkRange .r900 52 1 = true := by decide +kernel
theorem bin_900_53 : checkRange .r900 53 1 = true := by decide +kernel
theorem bin_900_54 : checkRange .r900 54 1 = true := by decide +kernel
theorem bin_900_55 : checkRange .r900 55 1 = true := by decide +kernel
theorem bin_900_56 : checkRange .r900 56 1 = true := by decide +kernel
theorem bin_900_57 : checkRange .r900 57 1 = true := by decide +kernel
theorem bin_900_58 : checkRange .r900 58 1 = true := by decide +kernel
theorem bin_900_59 : checkRange .r900 59 1 = true := by decide +kernel
theorem bin_900_60 : checkRange .r900 60 1 = true := by decide +kernel
theorem bin_900_61 : checkRange .r900 61 1 = true := by decide +kernel
theorem bin_900_62 : checkRange .r900 62 1 = true := by decide +kernel
theorem bin_900_63 : checkRange .r900 63 1 = true := by decide +kernel

theorem range_900_48 : Certified .r900 48 16 :=
  join (join (join (join (certify bin_900_48) (certify bin_900_49)) (join (certify bin_900_50) (certify bin_900_51))) (join (join (certify bin_900_52) (certify bin_900_53)) (join (certify bin_900_54) (certify bin_900_55)))) (join (join (join (certify bin_900_56) (certify bin_900_57)) (join (certify bin_900_58) (certify bin_900_59))) (join (join (certify bin_900_60) (certify bin_900_61)) (join (certify bin_900_62) (certify bin_900_63))))

end GlobalOptimality.MovingArc.PackedTicks
