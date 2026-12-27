import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_48 : checkRange .r150 48 1 = true := by decide +kernel
theorem bin_150_49 : checkRange .r150 49 1 = true := by decide +kernel
theorem bin_150_50 : checkRange .r150 50 1 = true := by decide +kernel
theorem bin_150_51 : checkRange .r150 51 1 = true := by decide +kernel
theorem bin_150_52 : checkRange .r150 52 1 = true := by decide +kernel
theorem bin_150_53 : checkRange .r150 53 1 = true := by decide +kernel
theorem bin_150_54 : checkRange .r150 54 1 = true := by decide +kernel
theorem bin_150_55 : checkRange .r150 55 1 = true := by decide +kernel
theorem bin_150_56 : checkRange .r150 56 1 = true := by decide +kernel
theorem bin_150_57 : checkRange .r150 57 1 = true := by decide +kernel
theorem bin_150_58 : checkRange .r150 58 1 = true := by decide +kernel
theorem bin_150_59 : checkRange .r150 59 1 = true := by decide +kernel
theorem bin_150_60 : checkRange .r150 60 1 = true := by decide +kernel
theorem bin_150_61 : checkRange .r150 61 1 = true := by decide +kernel
theorem bin_150_62 : checkRange .r150 62 1 = true := by decide +kernel
theorem bin_150_63 : checkRange .r150 63 1 = true := by decide +kernel

theorem range_150_48 : Certified .r150 48 16 :=
  join (join (join (join (certify bin_150_48) (certify bin_150_49)) (join (certify bin_150_50) (certify bin_150_51))) (join (join (certify bin_150_52) (certify bin_150_53)) (join (certify bin_150_54) (certify bin_150_55)))) (join (join (join (certify bin_150_56) (certify bin_150_57)) (join (certify bin_150_58) (certify bin_150_59))) (join (join (certify bin_150_60) (certify bin_150_61)) (join (certify bin_150_62) (certify bin_150_63))))

end GlobalOptimality.MovingArc.PackedTicks
