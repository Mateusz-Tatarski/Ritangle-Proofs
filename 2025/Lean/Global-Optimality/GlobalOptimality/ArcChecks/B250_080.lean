import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_80 : checkRange .r250 80 1 = true := by decide +kernel
theorem bin_250_81 : checkRange .r250 81 1 = true := by decide +kernel
theorem bin_250_82 : checkRange .r250 82 1 = true := by decide +kernel
theorem bin_250_83 : checkRange .r250 83 1 = true := by decide +kernel
theorem bin_250_84 : checkRange .r250 84 1 = true := by decide +kernel
theorem bin_250_85 : checkRange .r250 85 1 = true := by decide +kernel
theorem bin_250_86 : checkRange .r250 86 1 = true := by decide +kernel
theorem bin_250_87 : checkRange .r250 87 1 = true := by decide +kernel
theorem bin_250_88 : checkRange .r250 88 1 = true := by decide +kernel
theorem bin_250_89 : checkRange .r250 89 1 = true := by decide +kernel
theorem bin_250_90 : checkRange .r250 90 1 = true := by decide +kernel
theorem bin_250_91 : checkRange .r250 91 1 = true := by decide +kernel
theorem bin_250_92 : checkRange .r250 92 1 = true := by decide +kernel
theorem bin_250_93 : checkRange .r250 93 1 = true := by decide +kernel
theorem bin_250_94 : checkRange .r250 94 1 = true := by decide +kernel
theorem bin_250_95 : checkRange .r250 95 1 = true := by decide +kernel

theorem range_250_80 : Certified .r250 80 16 :=
  join (join (join (join (certify bin_250_80) (certify bin_250_81)) (join (certify bin_250_82) (certify bin_250_83))) (join (join (certify bin_250_84) (certify bin_250_85)) (join (certify bin_250_86) (certify bin_250_87)))) (join (join (join (certify bin_250_88) (certify bin_250_89)) (join (certify bin_250_90) (certify bin_250_91))) (join (join (certify bin_250_92) (certify bin_250_93)) (join (certify bin_250_94) (certify bin_250_95))))

end GlobalOptimality.MovingArc.PackedTicks
