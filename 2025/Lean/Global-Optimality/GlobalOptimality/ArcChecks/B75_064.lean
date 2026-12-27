import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_75_64 : checkRange .r75 64 1 = true := by decide +kernel
theorem bin_75_65 : checkRange .r75 65 1 = true := by decide +kernel
theorem bin_75_66 : checkRange .r75 66 1 = true := by decide +kernel
theorem bin_75_67 : checkRange .r75 67 1 = true := by decide +kernel
theorem bin_75_68 : checkRange .r75 68 1 = true := by decide +kernel
theorem bin_75_69 : checkRange .r75 69 1 = true := by decide +kernel
theorem bin_75_70 : checkRange .r75 70 1 = true := by decide +kernel
theorem bin_75_71 : checkRange .r75 71 1 = true := by decide +kernel
theorem bin_75_72 : checkRange .r75 72 1 = true := by decide +kernel
theorem bin_75_73 : checkRange .r75 73 1 = true := by decide +kernel
theorem bin_75_74 : checkRange .r75 74 1 = true := by decide +kernel
theorem bin_75_75 : checkRange .r75 75 1 = true := by decide +kernel
theorem bin_75_76 : checkRange .r75 76 1 = true := by decide +kernel
theorem bin_75_77 : checkRange .r75 77 1 = true := by decide +kernel
theorem bin_75_78 : checkRange .r75 78 1 = true := by decide +kernel
theorem bin_75_79 : checkRange .r75 79 1 = true := by decide +kernel

theorem range_75_64 : Certified .r75 64 16 :=
  join (join (join (join (certify bin_75_64) (certify bin_75_65)) (join (certify bin_75_66) (certify bin_75_67))) (join (join (certify bin_75_68) (certify bin_75_69)) (join (certify bin_75_70) (certify bin_75_71)))) (join (join (join (certify bin_75_72) (certify bin_75_73)) (join (certify bin_75_74) (certify bin_75_75))) (join (join (certify bin_75_76) (certify bin_75_77)) (join (certify bin_75_78) (certify bin_75_79))))

end GlobalOptimality.MovingArc.PackedTicks
