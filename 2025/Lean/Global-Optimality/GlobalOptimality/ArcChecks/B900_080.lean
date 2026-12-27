import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_80 : checkRange .r900 80 1 = true := by decide +kernel
theorem bin_900_81 : checkRange .r900 81 1 = true := by decide +kernel
theorem bin_900_82 : checkRange .r900 82 1 = true := by decide +kernel
theorem bin_900_83 : checkRange .r900 83 1 = true := by decide +kernel
theorem bin_900_84 : checkRange .r900 84 1 = true := by decide +kernel
theorem bin_900_85 : checkRange .r900 85 1 = true := by decide +kernel
theorem bin_900_86 : checkRange .r900 86 1 = true := by decide +kernel
theorem bin_900_87 : checkRange .r900 87 1 = true := by decide +kernel
theorem bin_900_88 : checkRange .r900 88 1 = true := by decide +kernel
theorem bin_900_89 : checkRange .r900 89 1 = true := by decide +kernel
theorem bin_900_90 : checkRange .r900 90 1 = true := by decide +kernel
theorem bin_900_91 : checkRange .r900 91 1 = true := by decide +kernel
theorem bin_900_92 : checkRange .r900 92 1 = true := by decide +kernel
theorem bin_900_93 : checkRange .r900 93 1 = true := by decide +kernel
theorem bin_900_94 : checkRange .r900 94 1 = true := by decide +kernel
theorem bin_900_95 : checkRange .r900 95 1 = true := by decide +kernel

theorem range_900_80 : Certified .r900 80 16 :=
  join (join (join (join (certify bin_900_80) (certify bin_900_81)) (join (certify bin_900_82) (certify bin_900_83))) (join (join (certify bin_900_84) (certify bin_900_85)) (join (certify bin_900_86) (certify bin_900_87)))) (join (join (join (certify bin_900_88) (certify bin_900_89)) (join (certify bin_900_90) (certify bin_900_91))) (join (join (certify bin_900_92) (certify bin_900_93)) (join (certify bin_900_94) (certify bin_900_95))))

end GlobalOptimality.MovingArc.PackedTicks
