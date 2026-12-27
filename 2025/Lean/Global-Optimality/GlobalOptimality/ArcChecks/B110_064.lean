import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_110_64 : checkRange .r110 64 1 = true := by decide +kernel
theorem bin_110_65 : checkRange .r110 65 1 = true := by decide +kernel
theorem bin_110_66 : checkRange .r110 66 1 = true := by decide +kernel
theorem bin_110_67 : checkRange .r110 67 1 = true := by decide +kernel
theorem bin_110_68 : checkRange .r110 68 1 = true := by decide +kernel
theorem bin_110_69 : checkRange .r110 69 1 = true := by decide +kernel
theorem bin_110_70 : checkRange .r110 70 1 = true := by decide +kernel
theorem bin_110_71 : checkRange .r110 71 1 = true := by decide +kernel
theorem bin_110_72 : checkRange .r110 72 1 = true := by decide +kernel
theorem bin_110_73 : checkRange .r110 73 1 = true := by decide +kernel
theorem bin_110_74 : checkRange .r110 74 1 = true := by decide +kernel
theorem bin_110_75 : checkRange .r110 75 1 = true := by decide +kernel
theorem bin_110_76 : checkRange .r110 76 1 = true := by decide +kernel
theorem bin_110_77 : checkRange .r110 77 1 = true := by decide +kernel
theorem bin_110_78 : checkRange .r110 78 1 = true := by decide +kernel
theorem bin_110_79 : checkRange .r110 79 1 = true := by decide +kernel

theorem range_110_64 : Certified .r110 64 16 :=
  join (join (join (join (certify bin_110_64) (certify bin_110_65)) (join (certify bin_110_66) (certify bin_110_67))) (join (join (certify bin_110_68) (certify bin_110_69)) (join (certify bin_110_70) (certify bin_110_71)))) (join (join (join (certify bin_110_72) (certify bin_110_73)) (join (certify bin_110_74) (certify bin_110_75))) (join (join (certify bin_110_76) (certify bin_110_77)) (join (certify bin_110_78) (certify bin_110_79))))

end GlobalOptimality.MovingArc.PackedTicks
