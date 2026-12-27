import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_48 : checkRange .r200 48 1 = true := by decide +kernel
theorem bin_200_49 : checkRange .r200 49 1 = true := by decide +kernel
theorem bin_200_50 : checkRange .r200 50 1 = true := by decide +kernel
theorem bin_200_51 : checkRange .r200 51 1 = true := by decide +kernel
theorem bin_200_52 : checkRange .r200 52 1 = true := by decide +kernel
theorem bin_200_53 : checkRange .r200 53 1 = true := by decide +kernel
theorem bin_200_54 : checkRange .r200 54 1 = true := by decide +kernel
theorem bin_200_55 : checkRange .r200 55 1 = true := by decide +kernel
theorem bin_200_56 : checkRange .r200 56 1 = true := by decide +kernel
theorem bin_200_57 : checkRange .r200 57 1 = true := by decide +kernel
theorem bin_200_58 : checkRange .r200 58 1 = true := by decide +kernel
theorem bin_200_59 : checkRange .r200 59 1 = true := by decide +kernel
theorem bin_200_60 : checkRange .r200 60 1 = true := by decide +kernel
theorem bin_200_61 : checkRange .r200 61 1 = true := by decide +kernel
theorem bin_200_62 : checkRange .r200 62 1 = true := by decide +kernel
theorem bin_200_63 : checkRange .r200 63 1 = true := by decide +kernel

theorem range_200_48 : Certified .r200 48 16 :=
  join (join (join (join (certify bin_200_48) (certify bin_200_49)) (join (certify bin_200_50) (certify bin_200_51))) (join (join (certify bin_200_52) (certify bin_200_53)) (join (certify bin_200_54) (certify bin_200_55)))) (join (join (join (certify bin_200_56) (certify bin_200_57)) (join (certify bin_200_58) (certify bin_200_59))) (join (join (certify bin_200_60) (certify bin_200_61)) (join (certify bin_200_62) (certify bin_200_63))))

end GlobalOptimality.MovingArc.PackedTicks
