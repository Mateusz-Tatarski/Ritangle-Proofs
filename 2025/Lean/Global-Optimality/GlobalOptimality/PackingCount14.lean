import GlobalOptimality.PackingCount

namespace GlobalOptimality.MeshCount

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def packingProfile14 : List (ℕ × ℕ) := [
  (64090, 628), (64612, 634), (65204, 639), (65605, 645), (66105, 649), (66420, 654),
  (66674, 657), (66889, 659), (67105, 661), (67392, 664), (67796, 666), (68445, 670),
  (68850, 677), (69373, 681), (69941, 686), (70425, 691), (70964, 696), (71485, 702),
  (72000, 707), (72505, 712), (73125, 717), (73805, 723), (74308, 729), (74849, 734),
  (75205, 740), (75492, 743), (75709, 746), (75816, 748), (76388, 749), (77090, 755),
  (77904, 762), (78570, 770), (79129, 776), (79777, 782), (80282, 788), (80725, 793),
  (81316, 798), (81810, 803), (82153, 808), (82994, 812)
]

private theorem checked14 :
    packingCheck 18 16 4 318696 (18^2 * 16^2) (18^2 * 14^2) packingProfile14 = true := by
  decide +kernel

theorem packing14 {r : ℝ} (hr : 14 ≤ r) (hB : r < 16) :
    SiteCap r (4 + 318696/100000 * r^2) := by
  exact packingCheck_range (by decide) checked14 (by simpa using hr) (by simpa using hB)

end GlobalOptimality.MeshCount
