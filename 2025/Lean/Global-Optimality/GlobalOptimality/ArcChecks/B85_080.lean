import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_80 : checkRange .r85 80 1 = true := by decide +kernel
theorem bin_85_81 : checkRange .r85 81 1 = true := by decide +kernel
theorem bin_85_82 : checkRange .r85 82 1 = true := by decide +kernel
theorem bin_85_83 : checkRange .r85 83 1 = true := by decide +kernel
theorem bin_85_84 : checkRange .r85 84 1 = true := by decide +kernel
theorem bin_85_85 : checkRange .r85 85 1 = true := by decide +kernel
theorem bin_85_86 : checkRange .r85 86 1 = true := by decide +kernel
theorem bin_85_87 : checkRange .r85 87 1 = true := by decide +kernel
theorem bin_85_88 : checkRange .r85 88 1 = true := by decide +kernel
theorem bin_85_89 : checkRange .r85 89 1 = true := by decide +kernel
theorem bin_85_90 : checkRange .r85 90 1 = true := by decide +kernel
theorem bin_85_91 : checkRange .r85 91 1 = true := by decide +kernel
theorem bin_85_92 : checkRange .r85 92 1 = true := by decide +kernel
theorem bin_85_93 : checkRange .r85 93 1 = true := by decide +kernel
theorem bin_85_94 : checkRange .r85 94 1 = true := by decide +kernel
theorem bin_85_95 : checkRange .r85 95 1 = true := by decide +kernel

theorem range_85_80 : Certified .r85 80 16 :=
  join (join (join (join (certify bin_85_80) (certify bin_85_81)) (join (certify bin_85_82) (certify bin_85_83))) (join (join (certify bin_85_84) (certify bin_85_85)) (join (certify bin_85_86) (certify bin_85_87)))) (join (join (join (certify bin_85_88) (certify bin_85_89)) (join (certify bin_85_90) (certify bin_85_91))) (join (join (certify bin_85_92) (certify bin_85_93)) (join (certify bin_85_94) (certify bin_85_95))))

end GlobalOptimality.MovingArc.PackedTicks
