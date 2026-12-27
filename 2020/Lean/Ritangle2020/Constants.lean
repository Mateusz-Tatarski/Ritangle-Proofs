module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact lengths, rounding and rational inequalities for the two rectangles. -/
namespace Ritangle2020

noncomputable section
open Real

def k : ℝ := √(1 + π / 3 - √3)
def squareLength : ℝ := √2 + k
def wideLength : ℝ := 1 + π / 3 + √3 / 2

theorem sqrt_two_bounds : 1.414213 ≤ √2 ∧ √2 ≤ 1.414214 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · norm_num

theorem sqrt_three_bounds : 1.732050 ≤ √3 ∧ √3 ≤ 1.732051 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · norm_num

theorem sqrt_pi_bounds : 1.77245 ≤ √π ∧ √π ≤ 1.77246 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [pi_gt_d6]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [pi_lt_d6]

theorem sqrt_half_pi_bounds : 1.25331 ≤ √(π/2) ∧ √(π/2) ≤ 1.25332 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [pi_gt_d6]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [pi_lt_d6]

theorem sqrt_two_pi_bounds : 2.5066 ≤ √(2*π) ∧ √(2*π) ≤ 2.5067 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [pi_gt_d6]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [pi_lt_d6]

theorem k_bounds : 0.561378 ≤ k ∧ k ≤ 0.561381 := by
  unfold k
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [pi_gt_d6, sqrt_three_bounds.2]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [pi_lt_d6, sqrt_three_bounds.1]

theorem square_bounds : 1.97559 < squareLength ∧ squareLength < 1.97560 := by
  unfold squareLength
  constructor
  · linarith [sqrt_two_bounds.1, k_bounds.1]
  · linarith [sqrt_two_bounds.2, k_bounds.2]

theorem wide_bounds : 2.91322 < wideLength ∧ wideLength < 2.91323 := by
  unfold wideLength
  constructor
  · linarith [pi_gt_d6, sqrt_three_bounds.1]
  · linarith [pi_lt_d6, sqrt_three_bounds.2]

theorem square_round : round (10000 * squareLength) = 19756 := by
  rw [round_eq_iff]
  constructor
  · norm_num
    linarith [square_bounds.1]
  · norm_num
    linarith [square_bounds.2]

theorem wide_round : round (10000 * wideLength) = 29132 := by
  rw [round_eq_iff]
  constructor
  · norm_num
    linarith [wide_bounds.1]
  · norm_num
    linarith [wide_bounds.2]

theorem rectangle_corner_gap : wideLength < 3 / √2 + k * √2 := by
  have h : (3:ℝ) / √2 = 3 * √2 / 2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    field_simp
    nlinarith
  rw [h]
  have h₁ : (0.561378:ℝ) * 1.414213 ≤ k * √2 :=
    mul_le_mul k_bounds.1 sqrt_two_bounds.1 (by norm_num) (by linarith [k_bounds.1])
  linarith [sqrt_two_bounds.1, wide_bounds.2]

end
end Ritangle2020
