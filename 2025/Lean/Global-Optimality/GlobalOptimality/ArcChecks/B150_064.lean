import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_150_64 : checkRange .r150 64 1 = true := by decide +kernel
theorem bin_150_65 : checkRange .r150 65 1 = true := by decide +kernel
theorem bin_150_66 : checkRange .r150 66 1 = true := by decide +kernel
theorem bin_150_67 : checkRange .r150 67 1 = true := by decide +kernel
theorem bin_150_68 : checkRange .r150 68 1 = true := by decide +kernel
theorem bin_150_69 : checkRange .r150 69 1 = true := by decide +kernel
theorem bin_150_70 : checkRange .r150 70 1 = true := by decide +kernel
theorem bin_150_71 : checkRange .r150 71 1 = true := by decide +kernel
theorem bin_150_72 : checkRange .r150 72 1 = true := by decide +kernel
theorem bin_150_73 : checkRange .r150 73 1 = true := by decide +kernel
theorem bin_150_74 : checkRange .r150 74 1 = true := by decide +kernel
theorem bin_150_75 : checkRange .r150 75 1 = true := by decide +kernel
theorem bin_150_76 : checkRange .r150 76 1 = true := by decide +kernel
theorem bin_150_77 : checkRange .r150 77 1 = true := by decide +kernel
theorem bin_150_78 : checkRange .r150 78 1 = true := by decide +kernel
theorem bin_150_79 : checkRange .r150 79 1 = true := by decide +kernel

theorem range_150_64 : Certified .r150 64 16 :=
  join (join (join (join (certify bin_150_64) (certify bin_150_65)) (join (certify bin_150_66) (certify bin_150_67))) (join (join (certify bin_150_68) (certify bin_150_69)) (join (certify bin_150_70) (certify bin_150_71)))) (join (join (join (certify bin_150_72) (certify bin_150_73)) (join (certify bin_150_74) (certify bin_150_75))) (join (join (certify bin_150_76) (certify bin_150_77)) (join (certify bin_150_78) (certify bin_150_79))))

end GlobalOptimality.MovingArc.PackedTicks
