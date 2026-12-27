import GlobalOptimality.PackingCount14
import GlobalOptimality.PackingCount16
import GlobalOptimality.PackingCount20
import GlobalOptimality.PackingCount25
import GlobalOptimality.PackingCount30
import GlobalOptimality.PackingCount40
import GlobalOptimality.PackingCount50

/-! # Site caps used in the three preliminary packing tests -/

namespace GlobalOptimality

open MeshCount

theorem SiteCap.packing_25 {r : ℝ} (hr : 25 ≤ r) (hR : r < 75) :
    SiteCap r (4 + 0.9151*(2*Real.sqrt 3*r^2)) := by
  have h : SiteCap r (4 + 316999/100000*r^2) := by
    by_cases h1 : r < 27
    · exact packing25 hr h1
    by_cases h2 : r < 30
    · exact packing27 (le_of_not_gt h1) h2
    by_cases h3 : r < 35
    · exact packing30 (le_of_not_gt h2) h3
    by_cases h4 : r < 40
    · exact packing35 (le_of_not_gt h3) h4
    by_cases h5 : r < 50
    · exact packing40 (le_of_not_gt h4) h5
    by_cases h6 : r < 60
    · exact packing50 (le_of_not_gt h5) h6
    exact packing60 (le_of_not_gt h6) hR
  apply h.mono le_rfl
  have hs : 1.73205 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

theorem SiteCap.packing_20 {r : ℝ} (hr : 20 ≤ r) (hR : r < 75) :
    SiteCap r (5 + 0.91562*(2*Real.sqrt 3*r^2)) := by
  have h : SiteCap r (5 + 317179/100000*r^2) ∨
      SiteCap r (4 + 0.9151*(2*Real.sqrt 3*r^2)) := by
    by_cases h1 : r < 23
    · exact Or.inl (packing20 hr h1)
    by_cases h2 : r < 25
    · exact Or.inl (packing23 (le_of_not_gt h1) h2)
    exact Or.inr (SiteCap.packing_25 (le_of_not_gt h2) hR)
  rcases h with h|h
  · apply h.mono le_rfl
    have hs : 1.73205 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]
  · apply h.mono le_rfl
    nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg r)]

theorem SiteCap.packing_14 {r : ℝ} (hr : 14 ≤ r) (hR : r < 75) :
    SiteCap r (4 + 0.920*(2*Real.sqrt 3*r^2)) := by
  by_cases h1 : r < 20
  · have h : SiteCap r (4 + 318696/100000*r^2) := by
      by_cases h2 : r < 16
      · exact packing14 hr h2
      exact packing16 (le_of_not_gt h2) h1
    apply h.mono le_rfl
    have hs : 1.73205 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]
  · apply (SiteCap.packing_20 (le_of_not_gt h1) hR).mono le_rfl
    have hs : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

end GlobalOptimality
