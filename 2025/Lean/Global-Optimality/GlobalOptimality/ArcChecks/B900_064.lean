import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_900_64 : checkRange .r900 64 1 = true := by decide +kernel
theorem bin_900_65 : checkRange .r900 65 1 = true := by decide +kernel
theorem bin_900_66 : checkRange .r900 66 1 = true := by decide +kernel
theorem bin_900_67 : checkRange .r900 67 1 = true := by decide +kernel
theorem bin_900_68 : checkRange .r900 68 1 = true := by decide +kernel
theorem bin_900_69 : checkRange .r900 69 1 = true := by decide +kernel
theorem bin_900_70 : checkRange .r900 70 1 = true := by decide +kernel
theorem bin_900_71 : checkRange .r900 71 1 = true := by decide +kernel
theorem bin_900_72 : checkRange .r900 72 1 = true := by decide +kernel
theorem bin_900_73 : checkRange .r900 73 1 = true := by decide +kernel
theorem bin_900_74 : checkRange .r900 74 1 = true := by decide +kernel
theorem bin_900_75 : checkRange .r900 75 1 = true := by decide +kernel
theorem bin_900_76 : checkRange .r900 76 1 = true := by decide +kernel
theorem bin_900_77 : checkRange .r900 77 1 = true := by decide +kernel
theorem bin_900_78 : checkRange .r900 78 1 = true := by decide +kernel
theorem bin_900_79 : checkRange .r900 79 1 = true := by decide +kernel

theorem range_900_64 : Certified .r900 64 16 :=
  join (join (join (join (certify bin_900_64) (certify bin_900_65)) (join (certify bin_900_66) (certify bin_900_67))) (join (join (certify bin_900_68) (certify bin_900_69)) (join (certify bin_900_70) (certify bin_900_71)))) (join (join (join (certify bin_900_72) (certify bin_900_73)) (join (certify bin_900_74) (certify bin_900_75))) (join (join (certify bin_900_76) (certify bin_900_77)) (join (certify bin_900_78) (certify bin_900_79))))

end GlobalOptimality.MovingArc.PackedTicks
