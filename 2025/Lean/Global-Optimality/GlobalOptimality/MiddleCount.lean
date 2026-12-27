import GlobalOptimality.MeshCount
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Site caps for the middle radius

For squared radii in [100, 3600), the checker verifies intervals of
constant site cap. The right endpoint is open. Each interval starts where
the preceding interval ends, and its cap is tested against the linear
bound at the left endpoint. Beyond radius 60, unit squares suffice.
-/

namespace GlobalOptimality.MeshCount

/-- The critical band of §7.1, including its upper endpoint. -/
theorem card_le_32_critical {c : ℂ} {r : ℝ} (hr : r ^ 2 ≤ 581 / 64) :
    (discSiteFinset c r).card ≤ 32 := by
  apply check_sound (m := 8) (B := 4) (q := 582) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

/-- A row stores the next squared-radius threshold in units of 1/m²
and the corresponding upper site count. -/
def checkRate (m B stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (stop ≤ low)
  | low, (next, cap) :: rows =>
      decide (1000 * m^2 * cap ≤ 2000 * m^2 + 3225 * low) &&
        check m B next cap && checkRate m B stop next rows

theorem checkRate_sound {m B stop low : ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0 < m) (hc : checkRate m B stop low rows = true)
    {c : ℂ} {r : ℝ} (hr : r ≤ B)
    (hlo : low ≤ (m : ℝ)^2 * r^2) (hhi : (m : ℝ)^2 * r^2 < stop) :
    ((discSiteFinset c r).card : ℝ) - 2 ≤ 3.225 * r^2 := by
  induction rows generalizing low with
  | nil =>
    have h : stop ≤ low := of_decide_eq_true hc
    exact False.elim ((not_lt_of_ge ((Nat.cast_le.mpr h).trans hlo)) hhi)
  | cons row rows ih =>
    obtain ⟨next, cap⟩ := row
    simp only [checkRate, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases ht : (m : ℝ)^2 * r^2 < next
    · have hcap : ((discSiteFinset c r).card : ℝ) ≤ cap :=
        Nat.cast_le.mpr (check_sound hm hc.1.2 hr ht)
      have hrate : 1000 * (m : ℝ)^2 * cap ≤ 2000 * (m : ℝ)^2 + 3225 * low := by
        exact_mod_cast hc.1.1
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)^2 by positivity)
      linarith only [hrate, hlo, mul_le_mul_of_nonneg_left hcap (sq_nonneg (m : ℝ))]
    · exact ih hc.2 (le_of_not_gt ht)

private theorem tile_rate {c : ℂ} {r : ℝ} (hr : 60 ≤ r) :
    ((discSiteFinset c r).card : ℝ) - 2 ≤ 3.225 * r^2 := by
  have hp : 0 ≤ r := by linarith
  have hs : Real.sqrt (1/2) ≤ 0.708 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hs' : r + Real.sqrt (1/2) ≤ 1.0118 * r := by linarith
  have he := discSiteFinset_card_le_tile_area c hp
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ r + Real.sqrt (1/2)) hs' 2
  have h₂ := mul_le_mul Real.pi_lt_d6.le h₁ (sq_nonneg _) (by norm_num)
  nlinarith [sq_nonneg r]

private def rate100 : List (ℕ × ℕ) := [
  (14544, 324), (14677, 327), (14760, 330), (14884, 332), (15028, 335), (15145, 338),
  (15293, 341), (15457, 344), (15696, 348), (15860, 353), (16136, 357), (16285, 363),
  (16385, 366), (16488, 368), (16525, 371), (16693, 372), (16776, 375), (16900, 377),
  (17090, 380), (17321, 384)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem rate100_checked : checkRate 12 11 17280 14400 rate100 = true := by
  decide +kernel

private def rate120 : List (ℕ × ℕ) := [
  (7760, 389), (7844, 393), (7913, 397), (7985, 400), (8066, 404), (8145, 408),
  (8192, 412), (8209, 414), (8245, 415), (8296, 417), (8320, 420), (8420, 421),
  (8480, 426), (8585, 429), (8660, 434), (8749, 438), (8818, 442), (8929, 446),
  (9025, 451), (9113, 456), (9241, 461), (9281, 467), (9344, 469), (9377, 472),
  (9425, 474), (9441, 476), (9472, 477), (9536, 479), (9554, 482), (9601, 483),
  (9685, 485), (9792, 490), (9898, 495), (10025, 500), (10138, 507), (10265, 512),
  (10370, 519), (10400, 524), (10489, 526), (10537, 530), (10585, 532), (10656, 535),
  (10784, 538), (10880, 545), (11024, 550), (11141, 557), (11257, 563), (11425, 569),
  (11570, 577), (11713, 585), (11840, 592), (11936, 598), (12025, 603), (12064, 607),
  (12178, 609)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem rate120_checked : checkRate 8 14 12160 7680 rate120 = true := by
  decide +kernel

private def rate190 : List (ℕ × ℕ) := [
  (6917, 614), (6976, 621), (7045, 626), (7120, 633), (7178, 639), (7225, 645),
  (7272, 649), (7345, 653), (7380, 659), (7418, 663), (7465, 666), (7549, 670),
  (7625, 678), (7696, 685), (7769, 691), (7825, 697), (7892, 702), (7969, 708),
  (8010, 715), (8077, 719), (8125, 725), (8221, 729), (8281, 738), (8369, 743),
  (8450, 751), (8546, 758), (8642, 767), (8730, 776), (8840, 784), (8900, 793),
  (9001, 799), (9090, 808), (9220, 816), (9333, 827), (9409, 838), (9509, 844),
  (9601, 853), (9698, 862), (9805, 870)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem rate190_checked : checkRate 6 17 9720 6840 rate190 = true := by
  decide +kernel

private def rate270 : List (ℕ × ℕ) := [
  (4352, 872), (4388, 879), (4420, 886), (4450, 892), (4481, 898), (4514, 905),
  (4525, 911), (4552, 914), (4573, 919), (4616, 923), (4640, 932), (4672, 937),
  (4698, 943), (4714, 948), (4745, 952), (4768, 958), (4810, 963), (4850, 971),
  (4896, 979), (4930, 988), (4957, 995), (5000, 1001), (5032, 1009), (5066, 1016),
  (5090, 1023), (5125, 1027), (5185, 1035), (5233, 1047), (5273, 1056), (5321, 1064),
  (5353, 1074), (5408, 1080), (5441, 1092), (5490, 1098), (5525, 1108), (5576, 1115),
  (5618, 1125), (5661, 1134), (5717, 1143), (5770, 1154), (5825, 1165), (5850, 1176),
  (5904, 1181), (5945, 1192), (6002, 1200), (6065, 1211), (6121, 1224), (6170, 1235),
  (6221, 1245), (6253, 1255), (6317, 1262), (6376, 1275), (6445, 1287), (6506, 1301),
  (6570, 1313), (6641, 1326), (6705, 1340), (6760, 1353), (6824, 1364), (6885, 1377),
  (6961, 1389), (7045, 1405), (7120, 1422), (7193, 1437), (7250, 1451), (7328, 1463),
  (7412, 1479), (7496, 1495), (7570, 1512), (7666, 1527), (7730, 1547), (7808, 1560),
  (7888, 1575), (7970, 1591), (8068, 1608), (8149, 1628), (8242, 1644), (8325, 1663),
  (8429, 1680), (8521, 1700), (8609, 1719), (8705, 1737), (8810, 1756), (8917, 1777),
  (9010, 1799), (9125, 1818), (9250, 1841), (9360, 1866), (9488, 1888), (9616, 1914),
  (9733, 1940), (9832, 1963), (9946, 1983), (10064, 2006), (10201, 2030), (10345, 2058),
  (10485, 2087), (10600, 2115)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem rate270_checked : checkRate 4 26 10560 4320 rate270 = true := by
  decide +kernel

private def rate660 : List (ℕ × ℕ) := [
  (2645, 2130), (2650, 2134), (2657, 2138), (2665, 2144), (2669, 2150), (2677, 2153),
  (2690, 2160), (2701, 2170), (2705, 2179), (2708, 2182), (2720, 2185), (2725, 2195),
  (2738, 2199), (2745, 2209), (2749, 2215), (2754, 2218), (2756, 2222), (2762, 2224),
  (2770, 2228), (2785, 2235), (2797, 2247), (2810, 2257), (2818, 2267), (2825, 2274),
  (2833, 2279), (2837, 2286), (2842, 2289), (2845, 2293), (2848, 2295), (2857, 2298),
  (2866, 2305), (2880, 2312), (2890, 2324), (2900, 2332), (2916, 2340), (2929, 2353),
  (2938, 2363), (2941, 2370), (2953, 2373), (2962, 2382), (2977, 2390), (2986, 2402),
  (2997, 2409), (3016, 2418), (3029, 2433), (3041, 2444), (3050, 2453), (3060, 2461),
  (3074, 2469), (3085, 2480), (3098, 2489), (3114, 2499), (3133, 2512), (3145, 2527),
  (3152, 2537), (3169, 2543), (3181, 2557), (3200, 2566), (3217, 2582), (3233, 2595),
  (3250, 2608), (3265, 2622), (3280, 2634), (3293, 2646), (3305, 2656), (3321, 2666),
  (3341, 2679), (3364, 2695), (3380, 2714), (3393, 2727), (3400, 2737), (3418, 2743),
  (3434, 2757), (3457, 2770), (3482, 2789), (3497, 2809), (3509, 2821), (3530, 2831),
  (3545, 2848), (3562, 2860), (3589, 2873), (3610, 2895), (3625, 2912), (3649, 2924),
  (3665, 2944), (3690, 2956), (3716, 2977), (3737, 2998), (3757, 3014), (3778, 3031),
  (3805, 3048), (3826, 3069), (3853, 3086), (3874, 3108), (3893, 3125), (3922, 3140),
  (3961, 3164), (3985, 3195), (4005, 3214), (4036, 3231), (4069, 3256), (4100, 3282),
  (4129, 3307), (4157, 3331), (4181, 3353), (4217, 3372), (4250, 3401), (4276, 3428),
  (4321, 3449), (4357, 3485), (4385, 3514), (4420, 3537), (4453, 3565), (4496, 3592),
  (4525, 3626), (4561, 3650), (4610, 3679), (4640, 3718), (4680, 3743), (4717, 3775),
  (4761, 3805), (4804, 3840), (4849, 3875), (4900, 3911), (4936, 3952), (4981, 3981),
  (5024, 4017), (5066, 4052), (5113, 4086), (5162, 4124), (5204, 4163), (5249, 4197),
  (5305, 4234), (5353, 4279), (5402, 4317), (5450, 4357), (5506, 4396), (5557, 4441),
  (5620, 4482), (5668, 4533), (5725, 4571), (5780, 4617), (5837, 4662), (5905, 4708),
  (5960, 4762), (6025, 4807), (6085, 4859), (6148, 4908), (6212, 4958), (6274, 5010),
  (6341, 5060), (6409, 5114), (6481, 5169), (6560, 5227), (6626, 5291), (6705, 5344),
  (6773, 5407), (6850, 5462), (6925, 5524), (7002, 5585), (7082, 5647), (7162, 5711),
  (7241, 5776), (7325, 5840), (7412, 5907), (7497, 5977), (7585, 6046), (7684, 6117),
  (7780, 6197), (7877, 6274), (7970, 6352), (8077, 6427), (8180, 6514), (8285, 6597),
  (8389, 6681), (8489, 6765), (8594, 6846), (8705, 6930), (8825, 7020), (8941, 7117),
  (9061, 7210), (9181, 7307), (9298, 7404), (9425, 7498), (9553, 7600), (9685, 7704),
  (9810, 7810), (9946, 7911), (10085, 8020), (10226, 8133), (10372, 8246), (10517, 8364),
  (10660, 8481), (10818, 8596), (10973, 8724), (11125, 8848), (11285, 8971), (11450, 9100),
  (11624, 9233), (11801, 9373), (11978, 9516), (12157, 9659), (12337, 9803), (12532, 9948),
  (12724, 10105), (12916, 10260), (13120, 10415), (13325, 10580), (13525, 10745), (13732, 10906),
  (13949, 11073), (14170, 11248), (14400, 11426)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem rate660_checked : checkRate 2 60 14400 2640 rate660 = true := by
  decide +kernel

theorem middle_rate {c : ℂ} {r : ℝ} (hq : 100 ≤ r ^ 2) :
    ((discSiteFinset c r).card : ℝ) - 2 ≤ 0.931 * (2 * Real.sqrt 3) * r ^ 2 := by
  have h : ((discSiteFinset c r).card : ℝ) - 2 ≤ 3.225 * r ^ 2 := by
    by_cases hneg : r < 0
    · have he : discSiteFinset c r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun _ hp => (not_le_of_gt hneg) (dist_nonneg.trans (mem_discSiteFinset.mp hp))
      simp [he]
      nlinarith
    by_cases h₁ : r ^ 2 < 120
    · apply checkRate_sound (by decide) rate100_checked
      all_goals norm_num
      all_goals nlinarith
    by_cases h₂ : r ^ 2 < 190
    · apply checkRate_sound (by decide) rate120_checked
      all_goals norm_num
      all_goals nlinarith
    by_cases h₃ : r ^ 2 < 270
    · apply checkRate_sound (by decide) rate190_checked
      all_goals norm_num
      all_goals nlinarith
    by_cases h₄ : r ^ 2 < 660
    · apply checkRate_sound (by decide) rate270_checked
      all_goals norm_num
      all_goals nlinarith
    by_cases h₅ : r ^ 2 < 3600
    · apply checkRate_sound (by decide) rate660_checked
      all_goals norm_num
      all_goals nlinarith
    exact tile_rate (by nlinarith)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  have h₃ : 1.73205 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

end GlobalOptimality.MeshCount
