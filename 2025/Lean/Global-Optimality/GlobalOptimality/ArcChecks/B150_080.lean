import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_80 : checkRange .r150 80 1 = true := by decide +kernel
theorem bin_150_81 : checkRange .r150 81 1 = true := by decide +kernel
theorem bin_150_82 : checkRange .r150 82 1 = true := by decide +kernel
theorem bin_150_83 : checkRange .r150 83 1 = true := by decide +kernel
theorem bin_150_84 : checkRange .r150 84 1 = true := by decide +kernel
theorem bin_150_85 : checkRange .r150 85 1 = true := by decide +kernel
theorem bin_150_86 : checkRange .r150 86 1 = true := by decide +kernel
theorem bin_150_87 : checkRange .r150 87 1 = true := by decide +kernel
theorem bin_150_88 : checkRange .r150 88 1 = true := by decide +kernel
theorem bin_150_89 : checkRange .r150 89 1 = true := by decide +kernel
theorem bin_150_90 : checkRange .r150 90 1 = true := by decide +kernel
theorem bin_150_91 : checkRange .r150 91 1 = true := by decide +kernel
theorem bin_150_92 : checkRange .r150 92 1 = true := by decide +kernel
theorem bin_150_93 : checkRange .r150 93 1 = true := by decide +kernel
theorem bin_150_94 : checkRange .r150 94 1 = true := by decide +kernel
theorem bin_150_95 : checkRange .r150 95 1 = true := by decide +kernel

theorem range_150_80 : Certified .r150 80 16 :=
  join (join (join (join (certify bin_150_80) (certify bin_150_81)) (join (certify bin_150_82) (certify bin_150_83))) (join (join (certify bin_150_84) (certify bin_150_85)) (join (certify bin_150_86) (certify bin_150_87)))) (join (join (join (certify bin_150_88) (certify bin_150_89)) (join (certify bin_150_90) (certify bin_150_91))) (join (join (certify bin_150_92) (certify bin_150_93)) (join (certify bin_150_94) (certify bin_150_95))))

end GlobalOptimality.MovingArc.PackedTicks
