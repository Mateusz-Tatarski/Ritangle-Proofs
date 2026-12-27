import GlobalOptimality.FourierSum

/-! # Tail of the Fourier weight sum

The bound for the central square needs only the elementary estimate
on the total mass of one-dimensional sinc weights. Beyond radius 100
we bound the radial denominator from below by 10 times the larger
coordinate. Two telescoping estimates then bound the remaining sum.
-/

namespace GlobalOptimality.DiscFourier
open Finset

theorem weight_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  rw [← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2

theorem weight_decay {n : ℕ} (hn : 0 < n) : weight n ≤ 130 / (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < (width : ℝ) := by norm_num [width]
  have hp : 0 < Real.pi * (width : ℝ) * n := by positivity
  have h₁ : (Real.pi * (width : ℝ))^2 * 130 ≥ 1 := by
    have hp' : (3.141 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
    have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141) hp' 2
    unfold width
    push_cast
    nlinarith
  unfold weight
  rw [Real.sinc_of_ne_zero hp.ne', div_pow, mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : Real.sin (Real.pi * (width : ℝ) * n)^2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n : ℝ))]

private theorem mass_telescoping {n : ℕ} (hn : 0 < n) :
    weight (n+1) + 130 / ((n : ℝ)+1) ≤ 130 / (n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_trans (add_le_add_left (weight_decay (Nat.succ_pos n)) _)
  push_cast
  field_simp
  linarith

theorem mass_bound (n : ℕ) : (∑ j ∈ range n, weight (j+1)) ≤ 23 := by
  have small (m : ℕ) : ∑ j ∈ range m, weight (j+1) ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range m, (1:ℝ) := sum_le_sum fun _ _ => weight_one _
      _ = _ := by simp
  by_cases h : n ≤ 12
  · exact (small n).trans (by exact_mod_cast (show n ≤ 23 by omega))
  have big (m : ℕ) (hm : 12 ≤ m) :
      (∑ j ∈ range m, weight (j+1)) + 130 / (m : ℝ) ≤ 23 := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hsmall := small 12
      norm_num at hsmall ⊢
      linarith
    | succ m hm ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [mass_telescoping (n := m) (by omega)]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 130 / (n : ℝ))).trans
    (big n (by omega))

noncomputable def shell (n : ℕ) : ℝ :=
  (∑ j ∈ range (n+1), 4 * termWeight n j) +
  ∑ i ∈ range (n-1), 4 * termWeight (i+1) n

theorem square_step (n : ℕ) : squareSum (n+1) = squareSum n + shell (n+1) := by
  unfold squareSum shell
  rw [sum_range_succ, Nat.add_sub_cancel]
  have h : (∑ i ∈ range n, ∑ j ∈ range (n+1+1), 4 * termWeight (i+1) j) =
      (∑ i ∈ range n, ∑ j ∈ range (n+1), 4 * termWeight (i+1) j) +
      (∑ i ∈ range n, 4 * termWeight (i+1) (n+1)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_range_succ _ _
  rw [h]
  abel

theorem radial_lower {n : ℕ} (hn : 100 ≤ n) (j : ℕ) :
    10 * (n : ℝ) ≤ radial n j := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (n : ℝ)^2 ≤ (n : ℝ)^2 + j^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  unfold radial
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((n : ℝ)^2)^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hn' 2
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ)^4 by positivity)]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₀ 3

theorem term_symm (i j : ℕ) : termWeight i j = termWeight j i := by
  unfold termWeight radial
  rw [mul_comm (weight i), add_comm ((i : ℝ)^2)]

theorem term_decay {n : ℕ} (hn : 100 ≤ n) (j : ℕ) :
    4 * termWeight n j ≤ (52 / (n : ℝ)^3) * weight j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb := radial_lower hn j
  have hw := weight_decay (n := n) (by omega)
  have hpos := weight_nonneg j
  unfold termWeight
  rw [← mul_div_assoc]
  calc
    _ ≤ 4 * (130 / (n : ℝ)^2 * weight j) / (10 * (n : ℝ)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hb
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hpos) (by norm_num)
    _ = _ := by field_simp; ring

theorem shell_decay {n : ℕ} (hn : 100 ≤ n) : shell n ≤ 2444 / (n : ℝ)^3 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold shell
  have h₁ : (∑ j ∈ range (n+1), 4 * termWeight n j) ≤
      52 / (n : ℝ)^3 * 24 := by
    apply (sum_le_sum fun j _ => term_decay hn j).trans
    rw [← mul_sum, sum_range_succ']
    have hz : weight 0 = 1 := by simp [weight, Real.sinc_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [mass_bound n]) (by positivity)
  have h₂ : (∑ i ∈ range (n-1), 4 * termWeight (i+1) n) ≤
      52 / (n : ℝ)^3 * 23 := by
    apply le_trans (b := ∑ i ∈ range (n-1), 52 / (n : ℝ)^3 * weight (i+1))
    · apply sum_le_sum
      intro i _
      rw [term_symm]
      exact term_decay hn _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mass_bound _) (by positivity)
  apply (add_le_add h₁ h₂).trans_eq
  ring

theorem shell_telescoping {n : ℕ} (hn : 100 ≤ n) :
    shell (n+1) + 1222 / ((n : ℝ)+1)^2 ≤ 1222 / (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (add_le_add_left (shell_decay (n := n+1) (by omega)) _).trans
  push_cast
  field_simp
  nlinarith

theorem total_bound (n : ℕ) : squareSum n ≤ 39.6742 := by
  by_cases hn : n ≤ 100
  · have h : squareSum n ≤ squareSum 100 := by
      apply monotone_nat_of_le_succ (f := squareSum) _ hn
      intro i
      rw [square_step]
      apply le_add_of_nonneg_right
      unfold shell
      have hpos (k l : ℕ) : 0 ≤ 4 * termWeight k l := by
        unfold termWeight radial
        exact mul_nonneg (by norm_num) (div_nonneg
          (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (by positivity))
      exact add_nonneg (sum_nonneg fun _ _ => hpos _ _) (sum_nonneg fun _ _ => hpos _ _)
    exact h.trans (square_bound.trans (by norm_num))
  have h (m : ℕ) (hm : 100 ≤ m) : squareSum m + 1222 / (m : ℝ)^2 ≤ 39.6742 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num; linarith [square_bound]
    | succ m hm ih =>
      rw [square_step, Nat.cast_succ]
      linarith [shell_telescoping hm]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1222 / (n : ℝ)^2)).trans
    (h n (by omega))

theorem coefficient_bound (n : ℕ) : 0.321 / (2 * Real.pi) * squareSum n ≤ 2.028631 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [total_bound n, Real.pi_gt_d6]

end GlobalOptimality.DiscFourier
