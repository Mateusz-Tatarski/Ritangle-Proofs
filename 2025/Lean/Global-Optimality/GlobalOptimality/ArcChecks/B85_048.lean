import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_48 : checkRange .r85 48 1 = true := by decide +kernel
theorem bin_85_49 : checkRange .r85 49 1 = true := by decide +kernel
theorem bin_85_50 : checkRange .r85 50 1 = true := by decide +kernel
theorem bin_85_51 : checkRange .r85 51 1 = true := by decide +kernel
theorem bin_85_52 : checkRange .r85 52 1 = true := by decide +kernel
theorem bin_85_53 : checkRange .r85 53 1 = true := by decide +kernel
theorem bin_85_54 : checkRange .r85 54 1 = true := by decide +kernel
theorem bin_85_55 : checkRange .r85 55 1 = true := by decide +kernel
theorem bin_85_56 : checkRange .r85 56 1 = true := by decide +kernel
theorem bin_85_57 : checkRange .r85 57 1 = true := by decide +kernel
theorem bin_85_58 : checkRange .r85 58 1 = true := by decide +kernel
theorem bin_85_59 : checkRange .r85 59 1 = true := by decide +kernel
theorem bin_85_60 : checkRange .r85 60 1 = true := by decide +kernel
theorem bin_85_61 : checkRange .r85 61 1 = true := by decide +kernel
theorem bin_85_62 : checkRange .r85 62 1 = true := by decide +kernel
theorem bin_85_63 : checkRange .r85 63 1 = true := by decide +kernel

theorem range_85_48 : Certified .r85 48 16 :=
  join (join (join (join (certify bin_85_48) (certify bin_85_49)) (join (certify bin_85_50) (certify bin_85_51))) (join (join (certify bin_85_52) (certify bin_85_53)) (join (certify bin_85_54) (certify bin_85_55)))) (join (join (join (certify bin_85_56) (certify bin_85_57)) (join (certify bin_85_58) (certify bin_85_59))) (join (join (certify bin_85_60) (certify bin_85_61)) (join (certify bin_85_62) (certify bin_85_63))))

end GlobalOptimality.MovingArc.PackedTicks
