import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_80 : checkRange .r200 80 1 = true := by decide +kernel
theorem bin_200_81 : checkRange .r200 81 1 = true := by decide +kernel
theorem bin_200_82 : checkRange .r200 82 1 = true := by decide +kernel
theorem bin_200_83 : checkRange .r200 83 1 = true := by decide +kernel
theorem bin_200_84 : checkRange .r200 84 1 = true := by decide +kernel
theorem bin_200_85 : checkRange .r200 85 1 = true := by decide +kernel
theorem bin_200_86 : checkRange .r200 86 1 = true := by decide +kernel
theorem bin_200_87 : checkRange .r200 87 1 = true := by decide +kernel
theorem bin_200_88 : checkRange .r200 88 1 = true := by decide +kernel
theorem bin_200_89 : checkRange .r200 89 1 = true := by decide +kernel
theorem bin_200_90 : checkRange .r200 90 1 = true := by decide +kernel
theorem bin_200_91 : checkRange .r200 91 1 = true := by decide +kernel
theorem bin_200_92 : checkRange .r200 92 1 = true := by decide +kernel
theorem bin_200_93 : checkRange .r200 93 1 = true := by decide +kernel
theorem bin_200_94 : checkRange .r200 94 1 = true := by decide +kernel
theorem bin_200_95 : checkRange .r200 95 1 = true := by decide +kernel

theorem range_200_80 : Certified .r200 80 16 :=
  join (join (join (join (certify bin_200_80) (certify bin_200_81)) (join (certify bin_200_82) (certify bin_200_83))) (join (join (certify bin_200_84) (certify bin_200_85)) (join (certify bin_200_86) (certify bin_200_87)))) (join (join (join (certify bin_200_88) (certify bin_200_89)) (join (certify bin_200_90) (certify bin_200_91))) (join (join (certify bin_200_92) (certify bin_200_93)) (join (certify bin_200_94) (certify bin_200_95))))

end GlobalOptimality.MovingArc.PackedTicks
