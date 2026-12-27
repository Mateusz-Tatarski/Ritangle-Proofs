module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Estimates for the arms of a cut

Section 5.1 of *Least-perimeter partitions into four equal areas*.
The bound on `C` uses the monotonicity of a sum of square roots, which
avoids differentiating a singular expression at either wall.
-/

namespace Ritangle2020
open Set MeasureTheory
noncomputable section

def Fp (p h : ℝ) : ℝ := ∫ s in (0:ℝ)..h, Real.sqrt (1 - p^2 * s^2)
def F (h : ℝ) : ℝ := Fp 1 h
def C (h : ℝ) : ℝ := F h + F (1-h)
def Cstar : ℝ := Real.pi / 6 + Real.sqrt 3 / 4

theorem Fp_deriv (p h : ℝ) :
    HasDerivAt (Fp p) (Real.sqrt (1 - p^2 * h^2)) h := by
  have hc : Continuous (fun s : ℝ => Real.sqrt (1 - p^2 * s^2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem F_deriv (h : ℝ) : HasDerivAt F (Real.sqrt (1 - h^2)) h := by
  unfold F
  simpa only [one_pow, one_mul] using Fp_deriv 1 h

theorem C_deriv (h : ℝ) :
    HasDerivAt C (Real.sqrt (1 - h^2) - Real.sqrt (1 - (1-h)^2)) h := by
  have hd := (F_deriv (1-h)).comp h ((hasDerivAt_const h (1 : ℝ)).sub (hasDerivAt_id h))
  convert (F_deriv h).add hd using 1 <;> try rfl
  simp [sub_eq_add_neg]

theorem F_eq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    F x = (x * Real.sqrt (1 - x^2) + Real.arcsin x) / 2 := by
  let G := fun y : ℝ => (y * Real.sqrt (1 - y^2) + Real.arcsin y) / 2
  have hG : Continuous G := by unfold G; fun_prop
  have he : ∀ y ∈ Ioo (0:ℝ) x, HasDerivAt G (Real.sqrt (1-y^2)) y := by
    intro y hy
    have hp : 0 < 1 - y^2 := by nlinarith [hy.1, hy.2]
    have hd := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).sqrt hp.ne'
    have ha := Real.hasDerivAt_arcsin (x := y) (by linarith [hy.1]) (by linarith [hy.2])
    convert (((hasDerivAt_id y).mul hd).add ha).div_const 2 using 1 <;> try rfl
    have hs := Real.sq_sqrt hp.le
    have hn := Real.sqrt_pos.2 hp
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    norm_num
    field_simp
    nlinarith
  have hc : Continuous (fun y : ℝ => Real.sqrt (1-y^2)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hG.continuousOn he
    (hc.intervalIntegrable _ _)
  simpa [F, Fp, G] using H

theorem C_half : C (1/2) = Cstar := by
  have ha : Real.arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hs : Real.sqrt (1 - (1/2:ℝ)^2) = Real.sqrt 3 / 2 := by
    rw [show (1 - (1/2:ℝ)^2) = 3/4 by norm_num, Real.sqrt_div (by norm_num)]
    rw [show Real.sqrt 4 = 2 by convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 1; norm_num]
  rw [C, show 1 - (1/2:ℝ) = 1/2 by norm_num, F_eq (by norm_num) (by norm_num), ha, hs]
  unfold Cstar
  ring

theorem C_one : C 1 = Real.pi/4 := by
  rw [C, sub_self, F_eq (by norm_num) (by norm_num), F_eq (by norm_num) (by norm_num)]
  simp [Real.arcsin_one]
  ring

theorem C_symm (h : ℝ) : C (1-h) = C h := by
  rw [C, C, sub_sub_cancel, add_comm]

private theorem root_sum_antitone :
    AntitoneOn (fun x : ℝ => Real.sqrt (1-x^2) + Real.sqrt (1-(1-x)^2)) (Icc (1/2) 1) := by
  intro x hx y hy hxy
  have h0 : x*(1-x) ≥ 0 := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  have h1 : y*(1-y) ≥ 0 := mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
  have hm : y*(1-y) ≤ x*(1-x) := by nlinarith [hx.1]
  have hv : (1-y^2)*(1-(1-y)^2) ≤ (1-x^2)*(1-(1-x)^2) := by
    have h := mul_le_mul hm (show 2+y*(1-y) ≤ 2+x*(1-x) by linarith) (by linarith) h0
    nlinarith
  have hxa : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have hxb : 0 ≤ 1-(1-x)^2 := by nlinarith [hx.1, hx.2]
  have hya : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
  have hyb : 0 ≤ 1-(1-y)^2 := by nlinarith [hy.1, hy.2]
  have hs := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_mul hya, Real.sqrt_mul hxa] at hs
  dsimp
  have hsq : (Real.sqrt (1-y^2) + Real.sqrt (1-(1-y)^2))^2 ≤
      (Real.sqrt (1-x^2) + Real.sqrt (1-(1-x)^2))^2 := by
    rw [add_sq, add_sq, Real.sq_sqrt hya, Real.sq_sqrt hyb, Real.sq_sqrt hxa, Real.sq_sqrt hxb]
    nlinarith
  nlinarith [Real.sqrt_nonneg (1-x^2), Real.sqrt_nonneg (1-(1-x)^2),
    Real.sqrt_nonneg (1-y^2), Real.sqrt_nonneg (1-(1-y)^2)]

private theorem C_antitone : AntitoneOn C (Icc (1/2) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (C_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (C_deriv x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' := interior_subset hx
  rw [(C_deriv x).deriv]
  exact sub_nonpos.mpr (Real.sqrt_le_sqrt (by nlinarith [hx'.1]))

private theorem C_loss_upper {x : ℝ} (hx : x ∈ Icc (1/2) 1) :
    Cstar - C x ≤ 11/16 * (x-1/2)^2 := by
  let D := fun y : ℝ => Cstar - C y - 11/16 * (y-1/2)^2
  let V := fun y : ℝ => Real.sqrt (1-y^2) + Real.sqrt (1-(1-y)^2)
  have hd (y : ℝ) : DifferentiableAt ℝ D y := by
    unfold D
    exact ((differentiableAt_const _).sub (C_deriv y).differentiableAt).sub
      ((differentiableAt_const _).mul ((differentiableAt_id.sub (differentiableAt_const _)).pow 2))
  have hV (y : ℝ) (hy : y ∈ Icc (1/2) 1) : 0 < V y := by
    have h : 0 < 1-(1-y)^2 := by nlinarith [hy.1, hy.2]
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h)
  have hder (y : ℝ) (hy : y ∈ Icc (1/2) 1) :
      deriv D y * V y = (2*y-1)*(1-11/16 * V y) := by
    have ha : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
    have hb : 0 ≤ 1-(1-y)^2 := by nlinarith [hy.1, hy.2]
    have he := ((hasDerivAt_const y Cstar).sub (C_deriv y)).sub
      (((hasDerivAt_id y).sub_const (1/2)).pow 2 |>.const_mul (11/16))
    have he' := he.deriv
    change deriv D y = _ at he'
    rw [he']
    dsimp [V]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h0 : D (1/2) = 0 := by dsimp [D]; rw [C_half]; ring
  have h1 : D 1 ≤ 0 := by
    have h3 : Real.sqrt 3 < 1733/1000 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    dsimp [D, Cstar]
    rw [C_one]
    linarith [Real.pi_gt_d2]
  apply sub_nonpos.mp
  change D x ≤ 0
  by_cases h : 1 ≤ 11/16 * V x
  · have hm : AntitoneOn D (Icc (1/2) x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableWithinAt)
      intro y hy
      have hy' := interior_subset hy
      have hyy : y ∈ Icc (1/2) 1 := ⟨hy'.1, hy'.2.trans hx.2⟩
      have hv : V x ≤ V y := root_sum_antitone hyy hx hy'.2
      apply nonpos_of_mul_nonpos_left _ (hV y hyy)
      rw [hder y hyy]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hy'.1]) (by linarith)
    exact (hm (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1).trans h0.le
  · have hm : MonotoneOn D (Icc x 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableWithinAt)
      intro y hy
      have hy' := interior_subset hy
      have hyy : y ∈ Icc (1/2) 1 := ⟨hx.1.trans hy'.1, hy'.2⟩
      have hv : V y ≤ V x := root_sum_antitone hx hyy hy'.1
      apply nonneg_of_mul_nonneg_left _ (hV y hyy)
      rw [hder y hyy]
      exact mul_nonneg (by linarith [hyy.1]) (by linarith)
    exact (hm (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2).trans h1

/-- The quadratic loss and the two endpoint bounds in (5.3). -/
theorem C_bounds {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    Real.pi/4 ≤ C h ∧ C h ≤ Cstar ∧ Cstar - C h ≤ 11/16 * (h-1/2)^2 := by
  have upper (x : ℝ) (hx : x ∈ Icc (1/2) 1) :
      Real.pi/4 ≤ C x ∧ C x ≤ Cstar ∧ Cstar - C x ≤ 11/16 * (x-1/2)^2 := by
    rw [← C_one, ← C_half]
    refine ⟨C_antitone hx (by norm_num) hx.2, C_antitone (by norm_num) hx hx.1, ?_⟩
    rw [C_half]
    exact C_loss_upper hx
  rcases le_total (1/2) h with hh | hh
  · exact upper h ⟨hh,h₁⟩
  · have u := upper (1-h) ⟨by linarith, by linarith⟩
    rw [C_symm, show (1-h-1/2)^2 = (h-1/2)^2 by ring] at u
    exact u


/-- Project the tangent onto the unit vector in (5.1). -/
theorem arm_projection (a x y : ℝ) (ha : |a| ≤ 1) :
    a*x + Real.sqrt (1-a^2)*y ≤ Real.sqrt (x^2+y^2) := by
  have h : 0 ≤ 1-a^2 := by nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
  have hsq : (a*x + Real.sqrt (1-a^2)*y)^2 ≤ x^2+y^2 := by
    nlinarith [sq_nonneg (a*y - Real.sqrt (1-a^2)*x),
      congrArg (fun t => t*(x^2+y^2)) (Real.sq_sqrt h)]
  nlinarith [Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity), Real.sqrt_nonneg (x^2+y^2)]

/-- Integral inequality on an arm with differentiable wall distance.
The hypotheses allow a nonmonotone distance (s) from the starting wall.
The length and area terms are the integrals of the speed and of (s z'),
respectively. -/
theorem arm_bound {s dz ds : ℝ → ℝ} {p : ℝ}
    (hstart : s 0 = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt s (ds t) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, |p*s t| ≤ 1)
    (hJ : IntervalIntegrable (fun t => s t * dz t) volume 0 1)
    (hL : IntervalIntegrable (fun t => Real.sqrt (dz t ^ 2 + ds t ^ 2)) volume 0 1)
    (hF : IntervalIntegrable (fun t => Real.sqrt (1-p^2*(s t)^2)*ds t) volume 0 1) :
    p * (∫ t in (0:ℝ)..1, s t * dz t) + Fp p (s 1) ≤
      ∫ t in (0:ℝ)..1, Real.sqrt (dz t ^ 2 + ds t ^ 2) := by
  have hf : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (Fp p ∘ s) (Real.sqrt (1-p^2*(s t)^2)*ds t) t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (Fp_deriv p (s t)).comp t (hd t ht)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hF
  simp [Function.comp_apply, hstart, show Fp p 0 = 0 by simp [Fp]] at hi
  rw [← hi, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hJ.const_mul p) hF]
  apply intervalIntegral.integral_mono_on zero_le_one ((hJ.const_mul p).add hF) hL
  intro t ht
  simpa only [mul_pow, mul_assoc] using arm_projection (p*s t) (dz t) (ds t) (hp t ht)

/-- Speed integral for an absolutely continuous planar path. -/
def armLength (s z : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.sqrt (deriv z t ^ 2 + deriv s t ^ 2)

def armMoment (s z : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, s t * deriv z t

theorem Fp_lipschitz (p : ℝ) : LipschitzWith 1 (Fp p) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (Fp_deriv p x).differentiableAt)
  intro x
  rw [(Fp_deriv p x).deriv]
  change ‖Real.sqrt (1-p^2*x^2)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  exact ⟨zero_le_one, by nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg x)]⟩

theorem arm_speed_integrable {s z : ℝ → ℝ}
    (hs : AbsolutelyContinuousOnInterval s 0 1)
    (hz : AbsolutelyContinuousOnInterval z 0 1) :
    IntervalIntegrable (fun t => Real.sqrt (deriv z t ^ 2 + deriv s t ^ 2)) volume 0 1 := by
  apply (hz.intervalIntegrable_deriv.abs.add hs.intervalIntegrable_deriv.abs).mono_fun'
  · exact (show Measurable (fun t => Real.sqrt (deriv z t ^ 2 + deriv s t ^ 2)) by fun_prop).aestronglyMeasurable
  · filter_upwards with t
    dsimp
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_mul_abs_self (deriv z t), abs_mul_abs_self (deriv s t),
      mul_nonneg (abs_nonneg (deriv z t)) (abs_nonneg (deriv s t))]

/-- Equation (5.1) for absolutely continuous coordinates. -/
theorem arm_bound_ac {s z : ℝ → ℝ} {p : ℝ}
    (hs : AbsolutelyContinuousOnInterval s 0 1)
    (hz : AbsolutelyContinuousOnInterval z 0 1)
    (hstart : s 0 = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, |p*s t| ≤ 1) :
    p * armMoment s z + Fp p (s 1) ≤ armLength s z := by
  have hJ := hz.intervalIntegrable_deriv.continuousOn_mul hs.continuousOn
  have hF := (Fp_lipschitz p).comp_absolutelyContinuousOnInterval hs
  have hi := hF.integral_deriv_eq_sub
  simp [Function.comp_apply, hstart, show Fp p 0 = 0 by simp [Fp]] at hi
  unfold armMoment armLength
  rw [← hi, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hJ.const_mul p) hF.intervalIntegrable_deriv]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one
    ((hJ.const_mul p).add hF.intervalIntegrable_deriv) (arm_speed_integrable hs hz)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hs.ae_differentiableAt.filter_mono
    (ae_mono Measure.restrict_le_self)] with t ht hd
  have h := (Fp_deriv p (s t)).comp t
    (hd (by rw [uIcc_of_le zero_le_one]; exact ht)).hasDerivAt
  rw [h.deriv]
  simpa only [mul_pow, mul_assoc] using arm_projection (p*s t) (deriv z t) (deriv s t) (hp t ht)

/-- The signed area identity for the two halves of a crosscut yields (5.2). -/
theorem span_bound {s₀ z₀ s₁ z₁ : ℝ → ℝ} {x h A : ℝ}
    (hs₀ : AbsolutelyContinuousOnInterval s₀ 0 1)
    (hz₀ : AbsolutelyContinuousOnInterval z₀ 0 1)
    (hs₁ : AbsolutelyContinuousOnInterval s₁ 0 1)
    (hz₁ : AbsolutelyContinuousOnInterval z₁ 0 1)
    (h₀ : s₀ 0 = 0) (h₁ : s₁ 0 = 0)
    (hh₀ : s₀ 1 = h) (hh₁ : s₁ 1 = 1-h)
    (hw₀ : ∀ t ∈ Icc (0:ℝ) 1, |s₀ t| ≤ 1)
    (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, |s₁ t| ≤ 1)
    (hA : A = x - armMoment s₀ z₀ - armMoment s₁ z₁) :
    C h + |x-A| ≤ armLength s₀ z₀ + armLength s₁ z₁ := by
  have hp₀ := arm_bound_ac (p := 1) hs₀ hz₀ h₀ (by simpa using hw₀)
  have hp₁ := arm_bound_ac (p := 1) hs₁ hz₁ h₁ (by simpa using hw₁)
  have hn₀ := arm_bound_ac (p := -1) hs₀ hz₀ h₀ (by simpa using hw₀)
  have hn₁ := arm_bound_ac (p := -1) hs₁ hz₁ h₁ (by simpa using hw₁)
  rw [hh₀] at hp₀ hn₀
  rw [hh₁] at hp₁ hn₁
  simp only [show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul, neg_one_mul, Fp] at hp₀ hp₁ hn₀ hn₁
  simp only [C, F, Fp, one_pow, one_mul]
  rw [abs_eq_max_neg, add_max]
  exact max_le (by linarith) (by linarith)

end
end Ritangle2020
