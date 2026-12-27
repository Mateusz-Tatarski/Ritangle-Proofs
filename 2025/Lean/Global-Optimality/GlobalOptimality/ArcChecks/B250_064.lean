import GlobalOptimality.ArcPacked

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem bin_250_64 : checkRange .r250 64 1 = true := by decide +kernel
theorem bin_250_65 : checkRange .r250 65 1 = true := by decide +kernel
theorem bin_250_66 : checkRange .r250 66 1 = true := by decide +kernel
theorem bin_250_67 : checkRange .r250 67 1 = true := by decide +kernel
theorem bin_250_68 : checkRange .r250 68 1 = true := by decide +kernel
theorem bin_250_69 : checkRange .r250 69 1 = true := by decide +kernel
theorem bin_250_70 : checkRange .r250 70 1 = true := by decide +kernel
theorem bin_250_71 : checkRange .r250 71 1 = true := by decide +kernel
theorem bin_250_72 : checkRange .r250 72 1 = true := by decide +kernel
theorem bin_250_73 : checkRange .r250 73 1 = true := by decide +kernel
theorem bin_250_74 : checkRange .r250 74 1 = true := by decide +kernel
theorem bin_250_75 : checkRange .r250 75 1 = true := by decide +kernel
theorem bin_250_76 : checkRange .r250 76 1 = true := by decide +kernel
theorem bin_250_77 : checkRange .r250 77 1 = true := by decide +kernel
theorem bin_250_78 : checkRange .r250 78 1 = true := by decide +kernel
theorem bin_250_79 : checkRange .r250 79 1 = true := by decide +kernel

theorem range_250_64 : Certified .r250 64 16 :=
  join (join (join (join (certify bin_250_64) (certify bin_250_65)) (join (certify bin_250_66) (certify bin_250_67))) (join (join (certify bin_250_68) (certify bin_250_69)) (join (certify bin_250_70) (certify bin_250_71)))) (join (join (join (certify bin_250_72) (certify bin_250_73)) (join (certify bin_250_74) (certify bin_250_75))) (join (join (certify bin_250_76) (certify bin_250_77)) (join (certify bin_250_78) (certify bin_250_79))))

end GlobalOptimality.MovingArc.PackedTicks
