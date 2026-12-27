import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_200_64 : checkRange .r200 64 1 = true := by decide +kernel
theorem bin_200_65 : checkRange .r200 65 1 = true := by decide +kernel
theorem bin_200_66 : checkRange .r200 66 1 = true := by decide +kernel
theorem bin_200_67 : checkRange .r200 67 1 = true := by decide +kernel
theorem bin_200_68 : checkRange .r200 68 1 = true := by decide +kernel
theorem bin_200_69 : checkRange .r200 69 1 = true := by decide +kernel
theorem bin_200_70 : checkRange .r200 70 1 = true := by decide +kernel
theorem bin_200_71 : checkRange .r200 71 1 = true := by decide +kernel
theorem bin_200_72 : checkRange .r200 72 1 = true := by decide +kernel
theorem bin_200_73 : checkRange .r200 73 1 = true := by decide +kernel
theorem bin_200_74 : checkRange .r200 74 1 = true := by decide +kernel
theorem bin_200_75 : checkRange .r200 75 1 = true := by decide +kernel
theorem bin_200_76 : checkRange .r200 76 1 = true := by decide +kernel
theorem bin_200_77 : checkRange .r200 77 1 = true := by decide +kernel
theorem bin_200_78 : checkRange .r200 78 1 = true := by decide +kernel
theorem bin_200_79 : checkRange .r200 79 1 = true := by decide +kernel

theorem range_200_64 : Certified .r200 64 16 :=
  join (join (join (join (certify bin_200_64) (certify bin_200_65)) (join (certify bin_200_66) (certify bin_200_67))) (join (join (certify bin_200_68) (certify bin_200_69)) (join (certify bin_200_70) (certify bin_200_71)))) (join (join (join (certify bin_200_72) (certify bin_200_73)) (join (certify bin_200_74) (certify bin_200_75))) (join (join (certify bin_200_76) (certify bin_200_77)) (join (certify bin_200_78) (certify bin_200_79))))

end GlobalOptimality.MovingArc.PackedTicks
