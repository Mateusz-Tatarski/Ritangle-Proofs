module

public import GlobalOptimality.ArcFrame

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real
open scoped ComplexConjugate

noncomputable section

theorem polar_sq (x y : ℂ) :
    dist x y ^ 2 = polarSq ‖x‖ ‖y‖ (x.arg-y.arg) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  rw [← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x,
      ← Complex.norm_mul_cos_arg y, ← Complex.norm_mul_sin_arg y, polarSq, cos_sub]
  linear_combination ‖x‖^2 * (cos_sq_add_sin_sq x.arg) +
    ‖y‖^2 * (cos_sq_add_sin_sq y.arg)

theorem arg_point {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (point r (-t)).arg = -arctan (t/r) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (point r (-t)).re from hr)))
  rw [← arctan_tan hl hu, Complex.tan_arg]
  simp [point, neg_div, arctan_neg]

theorem point_norm (x y : ℝ) : ‖point x (-y)‖ = √(x^2+y^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [point, pow_two]

theorem localPoint_dist (F : Frame) (θ : ℝ) (x y : ℂ) :
    dist (localPoint F θ x) (localPoint F θ y) = dist x y := by
  rw [dist_eq_norm, ← localPoint_sub, localPoint_norm, dist_eq_norm]

theorem localPoint_window (F : Frame) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    arccos (cos (θ-z.arg)) = |(localPoint F θ z).arg| := by
  have hn : localPoint F θ z ≠ 0 := norm_ne_zero_iff.mp (by
    rw [localPoint_norm]; exact norm_ne_zero_iff.mpr hz)
  have hcos : cos (θ-z.arg) = cos (localPoint F θ z).arg := by
    rw [cos_sub, Complex.cos_arg hz, Complex.sin_arg, Complex.cos_arg hn, localPoint_norm]
    unfold localPoint Frame.orient
    split <;> simp [ray, point, Complex.mul_re] <;> ring
  rw [hcos, ← cos_abs, arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

theorem localPoint_re {R a z : ℝ} {c : ℂ} (hR : 75 ≤ R) (hz : 0 < z)
    (hcover : dist c (point (R+z) (-a)) ≤ 3.015) :
    0 < c.re := by
  have hd := pow_le_pow_left₀ dist_nonneg hcover 2
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply] at hd
  simp only [Complex.sub_re, Complex.sub_im, point] at hd
  by_contra! h
  nlinarith [sq_nonneg (c.im - -a), sq_nonneg (c.re+75), mul_nonneg (neg_nonneg.mpr h) hz.le]

theorem owner_deviation {R r u a z : ℝ} {c : ℂ}
    (hR : 75 ≤ R) (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (hu : 0 < u) (hu' : u ≤ 0.97) (hz : 0 < z)
    (hsite : √((R+z)^2+a^2) = R+u)
    (hc : R+r ≤ ‖c‖) (hcover : dist c (point (R+z) (-a)) ≤ r) :
    |R*(-c.arg)-R*arctan (a/(R+z))| ≤ deviation u := by
  have hR0 : 0 < R := by linarith
  have hc' := localPoint_re hR hz (hcover.trans hr')
  have hp : 0 < (point (R+z) (-a)).re := by change 0 < R+z; positivity
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc')
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)
  have h3 := (abs_sub _ _).trans (show |c.arg| + |(point (R+z) (-a)).arg| ≤ π by linarith)
  have hd := pow_le_pow_left₀ dist_nonneg hcover 2
  rw [polar_sq, point_norm, hsite] at hd
  have he := middle_deviation hR hr hr' hu.le hu' hc h3 hd
  rw [arg_point (by positivity)] at he
  rw [show R*(-c.arg)-R*arctan (a/(R+z)) = -(R*(c.arg- -arctan (a/(R+z)))) by ring,
    abs_neg, abs_mul, abs_of_pos hR0]
  exact he

theorem owner_separation (band : Band) {R r t₀ : ℝ} {c d : ℂ} {i j : ℕ}
    (hR : (band.A:ℝ) ≤ R) (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (hc : R+r ≤ ‖c‖) (hc' : ‖c‖ ≤ R+r+0.97)
    (hd : R+r ≤ ‖d‖) (hd' : ‖d‖ ≤ R+r+0.97)
    (hsep : 2*r ≤ dist c d)
    (hi : |tickCoord i - (R*(-c.arg)+t₀)| ≤ 0.025)
    (hj : |tickCoord j - (R*(-d.arg)+t₀)| ≤ 0.025) :
    i+band.gap ≤ j ∨ j+band.gap ≤ i := by
  have hs := pow_le_pow_left₀ (show 0 ≤ 2*r by linarith) hsep 2
  rw [polar_sq, show c.arg-d.arg = -(-c.arg - -d.arg) by ring, polarSq, cos_neg] at hs
  exact band.separated_ticks hR hr hr' hc hc' hd hd' hs hi hj

end
end GlobalOptimality.MovingArc
