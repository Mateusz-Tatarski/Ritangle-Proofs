import Mathlib

/-! # A decreasing energy for the Fourier transform of a disc

The radial factor of the transform is the order-one Bessel function.
We use the order-zero and order-one recurrence to express the energy
and its derivative without taking a second derivative.
-/

namespace GlobalOptimality.DiscFourier

noncomputable section
open Set

def j₀ (x : ℝ) : ℝ := (Complex.besselJ 0 x).re
def j₁ (x : ℝ) : ℝ := (Complex.besselJ 1 x).re

theorem derivative_zero (x : ℝ) : HasDerivAt j₀ (-j₁ x) x := by
  have h := (Complex.analyticAt_besselJ_int 0 x).differentiableAt.hasDerivAt.real_of_complex
  have he := congrArg Complex.re (Complex.two_mul_deriv_besselJ_int 0 x)
  have hn : Complex.besselJ (-1) x = -Complex.besselJ 1 x := by
    simpa using Complex.besselJ_neg_int 1 x
  norm_num [hn] at he
  have he' : (deriv (Complex.besselJ 0) x).re = -j₁ x := by unfold j₁; linarith
  rw [Int.cast_zero, he'] at h
  exact h

theorem derivative_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt j₁ (j₀ x - j₁ x / x) x := by
  have h := (Complex.analyticAt_besselJ_int 1 x).differentiableAt.hasDerivAt.real_of_complex
  have he := congrArg Complex.re (Complex.mul_deriv_besselJ_eq_besselJ_sub_one_int 1 x)
  norm_num at he
  have he' : (deriv (Complex.besselJ 1) x).re = j₀ x - j₁ x / x := by
    unfold j₀ j₁
    field_simp
    linarith
  rw [Int.cast_one, he'] at h
  exact h

def energy (x : ℝ) := x * j₁ x ^ 2 + x * (x*j₀ x - j₁ x / 2)^2 / (x^2 - 3/4)

theorem derivative_energy {x : ℝ} (hx : 6 ≤ x) :
    HasDerivAt energy (-(3/2) * (x*j₀ x - j₁ x / 2)^2 / (x^2-3/4)^2) x := by
  have hx' : 0 < x := by linarith
  have hd : 0 < x^2-3/4 := by nlinarith
  have hi := hasDerivAt_id' x
  have h₀ := derivative_zero x
  have h₁ := derivative_one hx'
  have h := (hi.mul (h₁.pow 2)).add
    ((hi.mul (((hi.mul h₀).sub (h₁.div_const 2)).pow 2)).div
      ((hi.pow 2).sub_const (3/4)) hd.ne')
  convert h using 1
  · rfl
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, one_mul, mul_one]
  generalize he : x^2-3/4 = D
  have : 0 < D := he ▸ hd
  field_simp
  subst D
  ring

theorem energy_decreasing : AntitoneOn energy (Ici 6) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    exact (derivative_energy hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (derivative_energy (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(derivative_energy (interior_subset hx)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

theorem energy_lower {x : ℝ} (hx : 6 ≤ x) : x*j₁ x^2 ≤ energy x := by
  unfold energy
  have h : 0 < x^2-3/4 := by nlinarith
  have : 0 < x := by linarith
  exact le_add_of_nonneg_right (by positivity)

end
end GlobalOptimality.DiscFourier
