import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_85_64 : checkRange .r85 64 1 = true := by decide +kernel
theorem bin_85_65 : checkRange .r85 65 1 = true := by decide +kernel
theorem bin_85_66 : checkRange .r85 66 1 = true := by decide +kernel
theorem bin_85_67 : checkRange .r85 67 1 = true := by decide +kernel
theorem bin_85_68 : checkRange .r85 68 1 = true := by decide +kernel
theorem bin_85_69 : checkRange .r85 69 1 = true := by decide +kernel
theorem bin_85_70 : checkRange .r85 70 1 = true := by decide +kernel
theorem bin_85_71 : checkRange .r85 71 1 = true := by decide +kernel
theorem bin_85_72 : checkRange .r85 72 1 = true := by decide +kernel
theorem bin_85_73 : checkRange .r85 73 1 = true := by decide +kernel
theorem bin_85_74 : checkRange .r85 74 1 = true := by decide +kernel
theorem bin_85_75 : checkRange .r85 75 1 = true := by decide +kernel
theorem bin_85_76 : checkRange .r85 76 1 = true := by decide +kernel
theorem bin_85_77 : checkRange .r85 77 1 = true := by decide +kernel
theorem bin_85_78 : checkRange .r85 78 1 = true := by decide +kernel
theorem bin_85_79 : checkRange .r85 79 1 = true := by decide +kernel

theorem range_85_64 : Certified .r85 64 16 :=
  join (join (join (join (certify bin_85_64) (certify bin_85_65)) (join (certify bin_85_66) (certify bin_85_67))) (join (join (certify bin_85_68) (certify bin_85_69)) (join (certify bin_85_70) (certify bin_85_71)))) (join (join (join (certify bin_85_72) (certify bin_85_73)) (join (certify bin_85_74) (certify bin_85_75))) (join (join (certify bin_85_76) (certify bin_85_77)) (join (certify bin_85_78) (certify bin_85_79))))

end GlobalOptimality.MovingArc.PackedTicks
