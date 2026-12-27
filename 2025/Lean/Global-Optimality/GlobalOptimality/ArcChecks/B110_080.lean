import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_80 : checkRange .r110 80 1 = true := by decide +kernel
theorem bin_110_81 : checkRange .r110 81 1 = true := by decide +kernel
theorem bin_110_82 : checkRange .r110 82 1 = true := by decide +kernel
theorem bin_110_83 : checkRange .r110 83 1 = true := by decide +kernel
theorem bin_110_84 : checkRange .r110 84 1 = true := by decide +kernel
theorem bin_110_85 : checkRange .r110 85 1 = true := by decide +kernel
theorem bin_110_86 : checkRange .r110 86 1 = true := by decide +kernel
theorem bin_110_87 : checkRange .r110 87 1 = true := by decide +kernel
theorem bin_110_88 : checkRange .r110 88 1 = true := by decide +kernel
theorem bin_110_89 : checkRange .r110 89 1 = true := by decide +kernel
theorem bin_110_90 : checkRange .r110 90 1 = true := by decide +kernel
theorem bin_110_91 : checkRange .r110 91 1 = true := by decide +kernel
theorem bin_110_92 : checkRange .r110 92 1 = true := by decide +kernel
theorem bin_110_93 : checkRange .r110 93 1 = true := by decide +kernel
theorem bin_110_94 : checkRange .r110 94 1 = true := by decide +kernel
theorem bin_110_95 : checkRange .r110 95 1 = true := by decide +kernel

theorem range_110_80 : Certified .r110 80 16 :=
  join (join (join (join (certify bin_110_80) (certify bin_110_81)) (join (certify bin_110_82) (certify bin_110_83))) (join (join (certify bin_110_84) (certify bin_110_85)) (join (certify bin_110_86) (certify bin_110_87)))) (join (join (join (certify bin_110_88) (certify bin_110_89)) (join (certify bin_110_90) (certify bin_110_91))) (join (join (certify bin_110_92) (certify bin_110_93)) (join (certify bin_110_94) (certify bin_110_95))))

end GlobalOptimality.MovingArc.PackedTicks
