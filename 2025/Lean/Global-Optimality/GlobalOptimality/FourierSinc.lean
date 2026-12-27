import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Rational upper bounds for squared sinc factors

For the smoothing kernel of width 7/250, the argument modulo π has
only 250 possible residues. We use a degree-thirteen Taylor upper bound
and a Lipschitz error for the replacement of π by a rational number.
-/

namespace GlobalOptimality.DiscFourier
open Finset

def width : ℚ := 7 / 250
def piLower : ℚ := 314159265358 / 10^11
def scale : ℕ := 10000000

noncomputable def weight (n : ℕ) : ℝ :=
  Real.sinc (Real.pi * (width : ℝ) * n) ^ 2

def residue (n : ℕ) : ℕ := min (7*n % 250) (250 - 7*n % 250)

def poly (x : ℚ) : ℚ :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800

def sineUpper (n : ℕ) : ℚ :=
  poly (piLower * residue n / 250) + 1 / 10^11

def sincUpper (n : ℕ) : ℕ :=
  if n == 0 then scale else
    min scale ⌈(scale : ℚ) * (sineUpper n / (piLower * width * n))^2⌉₊

theorem pi_lower : (piLower : ℝ) ≤ Real.pi := by
  unfold piLower
  push_cast
  linarith [Real.pi_gt_d20]

theorem pi_error : Real.pi - (piLower : ℝ) ≤ 1 / 10^11 := by
  unfold piLower
  push_cast
  linarith [Real.pi_lt_d20]

theorem residue_bound (n : ℕ) : residue n ≤ 125 := by
  unfold residue
  omega

theorem sine_residue (n : ℕ) :
    |Real.sin (Real.pi * (width : ℝ) * n)| = Real.sin (Real.pi * residue n / 250) := by
  let k := 7 * n % 250
  let j := 7 * n / 250
  have h : 7*n = 250*j + k := by unfold j k; omega
  have h' : 7*(n : ℝ) = 250*j + k := by exact_mod_cast h
  have he : Real.pi * (width : ℝ) * n = Real.pi * k / 250 + j * Real.pi := by
    unfold width
    push_cast
    linarith [congrArg (fun x => Real.pi*x) h']
  have hk : k < 250 := by unfold k; omega
  rw [he, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hb : Real.pi * (k : ℝ) / 250 ≤ Real.pi := by
    have hk' : (k : ℝ) ≤ 250 := by exact_mod_cast hk.le
    nlinarith [Real.pi_pos]
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb)]
  change _ = Real.sin (Real.pi * ((min k (250-k) : ℕ) : ℝ) / 250)
  by_cases hmin : k ≤ 250-k
  · rw [min_eq_left hmin]
  · rw [min_eq_right (le_of_not_ge hmin), Nat.cast_sub hk.le]
    norm_num
    rw [show Real.pi * (250 - (k : ℝ)) / 250 = Real.pi - Real.pi*k/250 by ring,
      Real.sin_pi_sub]

theorem sin_poly (x : ℚ) (hx : 0 ≤ x) : Real.sin (x : ℝ) ≤ (poly x : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [poly]
  have h' : 0 < (x : ℝ) := by exact_mod_cast h
  have ht := Real.sin_lt_sum_of_pos (n := 7) h' (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  unfold poly
  push_cast
  linarith

theorem sine_bound (n : ℕ) :
    |Real.sin (Real.pi * (width : ℝ) * n)| ≤ (sineUpper n : ℝ) := by
  rw [sine_residue]
  let x := piLower * residue n / 250
  have hx : 0 ≤ x := by unfold x piLower; positivity
  have h := sin_poly x hx
  have he : (x : ℝ) = (piLower : ℝ) * residue n / 250 := by unfold x; push_cast; rfl
  have hdiff : |Real.pi * residue n / 250 - (x : ℝ)| ≤ 1 / 10^11 := by
    rw [he, show Real.pi * (residue n : ℝ) / 250 - (piLower : ℝ) * residue n / 250 =
      (Real.pi - (piLower : ℝ)) * residue n / 250 by ring]
    have hpos := sub_nonneg.mpr pi_lower
    rw [abs_of_nonneg (by positivity)]
    have hb : (residue n : ℝ) ≤ 125 := by exact_mod_cast residue_bound n
    nlinarith [mul_le_mul pi_error hb (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/10^11)]
  have hl := Real.abs_sin_sub_sin_le (Real.pi * residue n / 250) (x : ℝ)
  unfold sineUpper
  push_cast
  change _ ≤ (poly x : ℝ) + _
  linarith [le_abs_self (Real.sin (Real.pi * residue n / 250) - Real.sin (x : ℝ))]

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := sq_nonneg _

theorem weight_upper (n : ℕ) : weight n ≤ (sincUpper n : ℝ) / scale := by
  by_cases hn : n = 0
  · subst n
    norm_num [weight, sincUpper, scale]
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : 0 < (width : ℝ) := by unfold width; norm_num
  have hp : 0 < (piLower : ℝ) := by unfold piLower; norm_num
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  rw [le_div_iff₀ hscale]
  unfold sincUpper
  rw [ite_eq_right (by simp [hn]), Nat.cast_min]
  apply le_min
  · have hw : weight n ≤ 1 := by
      unfold weight
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2
    simpa using mul_le_mul_of_nonneg_right hw hscale.le
  · have h : |Real.sinc (Real.pi * (width : ℝ) * n)| ≤
        (sineUpper n : ℝ) / ((piLower : ℝ) * width * n) := by
      rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (show 0 < Real.pi * (width : ℝ) * n by positivity)]
      apply div_le_div₀ (le_trans (abs_nonneg _) (sine_bound n)) (sine_bound n)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lower hb.le) h₀.le
    have hw := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hw
    apply (mul_le_mul_of_nonneg_right hw hscale.le).trans
    rw [mul_comm]
    have hceil := (Rat.cast_le (K := ℝ)).mpr
      (Nat.le_ceil ((scale : ℚ) * (sineUpper n / (piLower * width * n))^2))
    push_cast at hceil
    exact hceil

end GlobalOptimality.DiscFourier
