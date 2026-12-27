import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_80 : checkRange .r75 80 1 = true := by decide +kernel
theorem bin_75_81 : checkRange .r75 81 1 = true := by decide +kernel
theorem bin_75_82 : checkRange .r75 82 1 = true := by decide +kernel
theorem bin_75_83 : checkRange .r75 83 1 = true := by decide +kernel
theorem bin_75_84 : checkRange .r75 84 1 = true := by decide +kernel
theorem bin_75_85 : checkRange .r75 85 1 = true := by decide +kernel
theorem bin_75_86 : checkRange .r75 86 1 = true := by decide +kernel
theorem bin_75_87 : checkRange .r75 87 1 = true := by decide +kernel
theorem bin_75_88 : checkRange .r75 88 1 = true := by decide +kernel
theorem bin_75_89 : checkRange .r75 89 1 = true := by decide +kernel
theorem bin_75_90 : checkRange .r75 90 1 = true := by decide +kernel
theorem bin_75_91 : checkRange .r75 91 1 = true := by decide +kernel
theorem bin_75_92 : checkRange .r75 92 1 = true := by decide +kernel
theorem bin_75_93 : checkRange .r75 93 1 = true := by decide +kernel
theorem bin_75_94 : checkRange .r75 94 1 = true := by decide +kernel
theorem bin_75_95 : checkRange .r75 95 1 = true := by decide +kernel

theorem range_75_80 : Certified .r75 80 16 :=
  join (join (join (join (certify bin_75_80) (certify bin_75_81)) (join (certify bin_75_82) (certify bin_75_83))) (join (join (certify bin_75_84) (certify bin_75_85)) (join (certify bin_75_86) (certify bin_75_87)))) (join (join (join (certify bin_75_88) (certify bin_75_89)) (join (certify bin_75_90) (certify bin_75_91))) (join (join (certify bin_75_92) (certify bin_75_93)) (join (certify bin_75_94) (certify bin_75_95))))

end GlobalOptimality.MovingArc.PackedTicks
