import GlobalOptimality.BesselSeries

/-! # Chord integral for a round disc

The cosine transform of the unit semicircle is evaluated using its
even moments. A derivative that vanishes at both endpoints gives the
moment recurrence without differentiating the semicircle at its endpoints.
-/

namespace GlobalOptimality.DiscFourier
open MeasureTheory Set Nat

noncomputable section

def chordWeight (z : ℝ) := Real.sqrt (1-z^2)
def moment (n : ℕ) := ∫ z in (-1:ℝ)..1, z^(2*n) * chordWeight z

theorem chordWeight_continuous : Continuous chordWeight := by unfold chordWeight; fun_prop

private theorem primitive_deriv (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun z => z^(2*n+1)*((1-z^2)*chordWeight z))
      (((2*n:ℝ)+1)*(x^(2*n)*chordWeight x) - ((2*n:ℝ)+4)*(x^(2*(n+1))*chordWeight x)) x := by
  have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have hi := hasDerivAt_id' x
  have hd := (hi.pow 2).const_sub 1
  have h := (hi.pow (2*n+1)).mul (hd.mul (hd.sqrt hp.ne'))
  unfold chordWeight
  convert h using 1
  norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_one]
  have hw := Real.sq_sqrt hp.le
  generalize ht : Real.sqrt (1-x^2) = w at hw ⊢
  have hwp : 0 < w := ht ▸ Real.sqrt_pos.mpr hp
  field_simp
  rw [show 2*(n+1) = 2*n+2 by omega, pow_add, pow_succ]
  linear_combination -(x^(2*n+2)) * hw

theorem moment_rec (n : ℕ) :
    ((2*n:ℝ)+4)*moment (n+1) = ((2*n:ℝ)+1)*moment n := by
  have hw := chordWeight_continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) (by fun_prop)
    (fun x hx => primitive_deriv n hx) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  · norm_num at h
    exact (sub_eq_zero.mp h).symm
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem moment_eq (n : ℕ) :
    moment n = Real.pi * (2*n).factorial / (2 * 4^n * (n.factorial:ℝ) * (n+1).factorial) := by
  induction n with
  | zero => simpa [moment, chordWeight] using integral_sqrt_one_sub_sq
  | succ n ih =>
    apply (mul_left_cancel₀ (show (2*n:ℝ)+4 ≠ 0 by positivity))
    rw [moment_rec, ih, show 2*(n+1) = 2*n+1+1 by omega, factorial_succ (2*n+1),
      factorial_succ (2*n), factorial_succ (n+1), pow_succ]
    rw [factorial_succ n]
    push_cast
    field_simp
    ring

private theorem cos_integral_sum (x : ℝ) :
    HasSum (fun n => ∫ z in (-1:ℝ)..1, ((-1)^n * (x*z)^(2*n) / (2*n).factorial) * chordWeight z)
      (∫ z in (-1:ℝ)..1, Real.cos (x*z) * chordWeight z) := by
  let majorant (n : ℕ) (_ : ℝ) := |x|^(2*n) / ((2*n).factorial:ℝ)
  have hw := chordWeight_continuous
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) majorant
  · intro n
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro n
    filter_upwards with z hz
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    have h₁ : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2⟩
    have h₂ : |chordWeight z| ≤ 1 := by
      rw [chordWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_pow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2*n).factorial:ℝ))]
    apply (mul_le_of_le_one_right (by positivity) h₂).trans
    unfold majorant
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) h₁) _)
      (by positivity)
  · filter_upwards with z _
    exact (Real.summable_pow_div_factorial |x|).comp_injective (fun i j h => by omega)
  · unfold majorant
    exact intervalIntegrable_const
  · filter_upwards with z _
    exact (Real.hasSum_cos (x*z)).mul_right (chordWeight z)

/-- The transform with the factor x retained also holds at x = 0. -/
theorem chord_transform (x : ℝ) :
    x * (∫ z in (-1:ℝ)..1, Real.cos (x*z)*chordWeight z) = Real.pi * j₁ x := by
  have h := (cos_integral_sum x).mul_left x
  have h' := (series 1 x).mul_left Real.pi
  rw [Nat.cast_one] at h'
  apply h.unique
  change HasSum _ (Real.pi*(Complex.besselJ 1 x).re)
  convert h' using 1
  funext n
  simp_rw [mul_pow, div_mul_eq_mul_div, mul_assoc]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change x * ((-1)^n * (x^(2*n)*moment n) / ((2*n).factorial:ℝ)) = _
  rw [moment_eq, term, pow_mul, show 1+n = n+1 by omega]
  rw [div_pow, div_pow, ← pow_mul, show 2^2 = (4:ℝ) by norm_num]
  field_simp
  ring_nf
  rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- Bound on the transform of the parallel chords at a nonzero
frequency u, in cycles per unit length. -/
theorem radial_decay {t u : ℝ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    |2*t^2*(∫ z in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u*z)*chordWeight z)| ≤
      0.321*Real.sqrt t/(u*Real.sqrt u) := by
  have ht' : 0 < t := by linarith
  have hu' : 0 < u := by linarith
  have hx : 6 ≤ 2*Real.pi*t*u := by
    calc
      6 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) ht).trans
        (le_mul_of_one_le_right (by positivity) hu)
  have he := chord_transform (2*Real.pi*t*u)
  have hb := decay hx
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hπ : 0.804 ≤ 0.321*Real.sqrt (2*Real.pi) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_d6]
  have h' : Real.sqrt t * Real.sqrt u * |j₁ (2*Real.pi*t*u)| ≤ 0.321 := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt (2*Real.pi) by positivity)
    linarith only [hb, hπ]
  rw [show 2*t^2*(∫ z in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u*z)*chordWeight z) =
      t/u*j₁ (2*Real.pi*t*u) by
        have hj : j₁ (2*Real.pi*t*u) =
            2*t*u*(∫ z in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u*z)*chordWeight z) := by
          apply mul_left_cancel₀ Real.pi_pos.ne'
          linarith only [he]
        rw [hj]
        field_simp]
  rw [abs_mul, abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = Real.sqrt t * (Real.sqrt t * Real.sqrt u * |j₁ (2*Real.pi*t*u)|) := by
      field_simp
      rw [Real.sq_sqrt ht'.le, mul_comm]
    _ ≤ Real.sqrt t * 0.321 := by gcongr
    _ = _ := by ring

end
end GlobalOptimality.DiscFourier
