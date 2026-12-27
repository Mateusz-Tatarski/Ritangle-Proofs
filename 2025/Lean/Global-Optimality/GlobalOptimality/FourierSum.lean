import GlobalOptimality.FourierSinc
import Mathlib.Data.Nat.Sqrt

/-! # The finite part of the Fourier bound

A square of radius 100 suffices. We round the denominator down and the
weights and final terms up. Each integer comparison is checked by Lean.
-/

namespace GlobalOptimality.DiscFourier
open Finset

noncomputable def radial (i j : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (((i : ℝ)^2 + j^2)^3))

noncomputable def termWeight (i j : ℕ) : ℝ := weight i * weight j / radial i j

def denominator (i j : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt ((i^2 + j^2)^3 * 1000^4))

def termUpper (i j : ℕ) : ℕ :=
  let d := scale * denominator i j
  (4 * sincUpper i * sincUpper j * 1000 + d - 1) / d

def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUpTo f n + f n

theorem sumUpTo_eq (f : ℕ → ℕ) (n : ℕ) : sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, sum_range_succ]

def quadrant (n : ℕ) : ℕ := sumUpTo (fun i => sumUpTo (termUpper (i+1)) (n+1)) n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem quadrant_checked : quadrant 100 ≤ 395520000 := by decide +kernel


theorem radial_pos {i : ℕ} (hi : 0 < i) (j : ℕ) : 0 < radial i j := by
  unfold radial
  positivity

theorem denominator_pos {i : ℕ} (hi : 0 < i) (j : ℕ) : 0 < denominator i j := by
  unfold denominator
  rw [Nat.sqrt_pos, Nat.sqrt_pos]
  positivity

theorem denominator_le (i j : ℕ) : (denominator i j : ℝ) ≤ 1000 * radial i j := by
  let q := ((i : ℝ)^2 + j^2)^3
  have hq : 0 ≤ q := by unfold q; positivity
  have h₀ : (denominator i j : ℝ)^2 ≤ ↑(Nat.sqrt ((i^2+j^2)^3 * 1000^4)) := by
    exact_mod_cast Nat.sqrt_le' (Nat.sqrt ((i^2+j^2)^3 * 1000^4))
  have h₁ : (↑(Nat.sqrt ((i^2+j^2)^3 * 1000^4)) : ℝ)^2 ≤ q * 1000^4 := by
    unfold q
    exact_mod_cast Nat.sqrt_le' ((i^2+j^2)^3 * 1000^4)
  have hr : (radial i j)^2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (by unfold radial; positivity))
  rw [mul_pow, hr]
  apply h₀.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hq]
  linarith

private theorem ceil_mul (n d : ℕ) (hd : 0 < d) :
    n ≤ (n + d - 1) / d * d := by
  have h := Nat.mod_add_div (n + d - 1) d
  rw [mul_comm d] at h
  have h' := Nat.mod_lt (n + d - 1) hd
  omega

theorem term_upper {i : ℕ} (hi : 0 < i) (j : ℕ) :
    4 * termWeight i j ≤ (termUpper i j : ℝ) / scale := by
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hden : 0 < (denominator i j : ℝ) := by exact_mod_cast denominator_pos hi j
  have hr := radial_pos hi j
  have hs := mul_le_mul (weight_upper i) (weight_upper j) (weight_nonneg j)
    (by positivity)
  have hnum := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
  have hceil : 4 * (sincUpper i : ℝ) * sincUpper j * 1000 ≤
      (termUpper i j : ℝ) * (scale * (denominator i j : ℝ)) := by
    exact_mod_cast ceil_mul (4 * sincUpper i * sincUpper j * 1000)
      (scale * denominator i j) (Nat.mul_pos (by norm_num [scale]) (denominator_pos hi j))
  unfold termWeight
  rw [← mul_div_assoc]
  calc
    _ ≤ 4 * ((sincUpper i : ℝ) / scale * ((sincUpper j : ℝ) / scale)) /
        ((denominator i j : ℝ) / 1000) := by
      apply div_le_div₀ (by positivity) hnum (by positivity)
      exact (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact denominator_le i j)
    _ ≤ _ := by
      field_simp
      linarith

noncomputable def squareSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range (n+1), 4 * termWeight (i+1) j

theorem square_bound : squareSum 100 ≤ 39.552 := by
  have h : squareSum 100 ≤ (quadrant 100 : ℝ) / scale := by
    unfold squareSum quadrant
    rw [sumUpTo_eq, Nat.cast_sum, sum_div]
    apply sum_le_sum
    intro i _
    rw [sumUpTo_eq, Nat.cast_sum, sum_div]
    exact sum_le_sum fun j _ => term_upper (Nat.succ_pos i) j
  apply h.trans
  have hc : (quadrant 100 : ℝ) ≤ 395520000 := by exact_mod_cast quadrant_checked
  rw [div_le_iff₀ (by norm_num [scale] : 0 < (scale : ℝ))]
  exact hc.trans (by norm_num [scale])

end GlobalOptimality.DiscFourier
