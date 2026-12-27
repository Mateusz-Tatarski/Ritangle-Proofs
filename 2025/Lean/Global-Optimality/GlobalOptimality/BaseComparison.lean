import GlobalOptimality.BaseAngles

/-! # The angle interval at a repeated radius

For the tangent lengths the derivative of the surplus has the sign of
a concave quadratic in the cosine. The quadratic is nonnegative at
the contact angle. It therefore suffices to compare the two endpoints.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section
set_option maxHeartbeats 1500000

private def denom (t y : ℝ) := 1 + 4*t^2 - 4*t*y
private def signPoly (t F y : ℝ) := F*y*denom t y - (1-2*t)*(y-2*t)

private theorem sign_between {t F u v : ℝ} (ht : 0 < t) (hf : |1-2*t| ≤ F)
    (hu : 0 ≤ signPoly t F u) (huv : u ≤ v) (hv : v ≤ t) : 0 ≤ signPoly t F v := by
  have hF := (abs_nonneg _).trans hf
  have he : 0 ≤ signPoly t F t := by
    have hb := (abs_le.mp hf).1
    unfold signPoly denom
    linarith only [mul_nonneg ht.le (show 0 ≤ F+(1-2*t) by linarith)]
  rcases (huv.trans hv).eq_or_lt with ha|ha
  · rwa [show v = t by linarith]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ha)
  have h₁ := mul_nonneg (sub_nonneg.mpr hv) hu
  have h₂ := mul_nonneg (sub_nonneg.mpr huv) he
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr huv))
    (sub_nonneg.mpr ha.le)) (mul_nonneg ht.le hF)
  unfold signPoly denom at *
  linarith only [h₁,h₂,h₃]

private theorem denom_pos {t z : ℝ} (hs : 0 < sin z) : 0 < denom t (cos z) := by
  unfold denom
  nlinarith only [sq_nonneg (2*t-cos z),sq_pos_of_pos hs,sin_sq_add_cos_sq z]

private theorem argA_deriv {t z : ℝ} (ht : 0 < t) (hs : 0 < sin z) :
    HasDerivAt (fun z => argA z (2*t)) (2*t*(cos z-2*t) / denom t (cos z)) z := by
  have h := ((hasDerivAt_cos z).const_sub (1/(2*t))).fun_div (hasDerivAt_sin z) hs.ne'
  unfold argA
  convert ((hasDerivAt_arctan _).comp z h).const_sub (π/2) using 1
  · rfl
  · have heq : 1+((1/(2*t)-cos z)/sin z)^2 =
        denom t (cos z)/(2*t*sin z)^2 := by
      unfold denom
      field_simp
      linear_combination 4*t^2 * sin_sq_add_cos_sq z
    rw [heq]
    have hp : 0 < denom t (cos z) := denom_pos hs
    field_simp
    linear_combination 2*t * sin_sq_add_cos_sq z

private def surplus (t F z : ℝ) :=
  2*t*F*sin z - (π*t^2 + (1-2*t)*argA z (2*t))

private theorem surplus_deriv {t F z : ℝ} (ht : 0 < t) (hs : 0 < sin z) :
    HasDerivAt (surplus t F) (2*t*signPoly t F (cos z) / denom t (cos z)) z := by
  have hp : 0 < denom t (cos z) := denom_pos hs
  unfold surplus
  convert ((hasDerivAt_sin z).const_mul (2*t*F)).sub
    (((argA_deriv ht hs).const_mul (1-2*t)).const_add (π*t^2)) using 1
  · unfold signPoly
    field_simp

private theorem endpoint_test {t F a b z : ℝ} (ht : 0 < t) (hf : |1-2*t| ≤ F)
    (ha : 0 < a) (hb : b < π) (he : cos a = t)
    (hl : 0 ≤ surplus t F a) (hr : 0 ≤ surplus t F b) (hz : z ∈ Icc a b) :
    0 ≤ surplus t F z := by
  have hsin (x : ℝ) (hx : x ∈ Icc a b) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) (hx.2.trans_lt hb)
  have hcos : AntitoneOn cos (Icc a b) := by
    intro x hx y hy hxy
    exact cos_le_cos_of_nonneg_of_le_pi (ha.le.trans hx.1) (hy.2.trans hb.le) hxy
  have H : ContinuousOn (surplus t F) (Icc a b) :=
    fun x hx => (surplus_deriv ht (hsin x hx)).continuousAt.continuousWithinAt
  have H' : DifferentiableOn ℝ (surplus t F) (Icc a b) :=
    fun x hx => (surplus_deriv ht (hsin x hx)).differentiableAt.differentiableWithinAt
  have hct (x : ℝ) (hx : x ∈ Icc a b) : cos x ≤ t :=
    (hcos (left_mem_Icc.mpr (hz.1.trans hz.2)) hx hx.1).trans_eq he
  by_cases h : 0 ≤ signPoly t F (cos z)
  · have hs : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hz.2
    have hm : MonotoneOn (surplus t F) (Icc a z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (H.mono hs)
        (H'.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      have h₀ := hsin x (hs hx')
      rw [(surplus_deriv ht h₀).deriv]
      exact div_nonneg (mul_nonneg (by positivity)
        (sign_between ht hf h (hcos (hs hx') hz hx'.2) (hct x (hs hx')))) (denom_pos h₀).le
    exact hl.trans (hm (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1)
  · have hs : Icc z b ⊆ Icc a b := Icc_subset_Icc hz.1 le_rfl
    have hm : AntitoneOn (surplus t F) (Icc z b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (H.mono hs)
        (H'.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      have h₀ := hsin x (hs hx')
      rw [(surplus_deriv ht h₀).deriv]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
        (denom_pos h₀).le
      by_contra! hp
      exact h (sign_between ht hf hp.le (hcos hz (hs hx') hx'.1) (hct z hz))
    exact hr.trans (hm (left_mem_Icc.mpr hz.2) (right_mem_Icc.mpr hz.2) hz.2)

private theorem angle_zero {a t : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2))
    (ht : 0 < t) (he : cos a = t) : argA a (2*t) = π-2*a := by
  have hs := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  apply argA_eq hs (by positivity) ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rw [cos_pi_sub,sin_pi_sub,sin_two_mul,cos_two_mul,he]
  ring

private theorem angle_end {a t : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2))
    (ht : 0 < t) (he : cos a = t) : argA (a+π/3) (2*t) = π/2-a := by
  have hs : 0 < sin (a+π/3) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ha.1,pi_pos]) (by linarith [ha.2,pi_pos])
  apply argA_eq hs (by positivity) ⟨by linarith [ha.2],by linarith [ha.1,pi_pos]⟩
  rw [cos_pi_div_two_sub,sin_pi_div_two_sub, sin_add, cos_add,cos_pi_div_three,he]
  have h := sin_sq_add_cos_sq a
  rw [he] at h
  linear_combination t*h

/-- The contact bound controls every triangle whose larger base angle
lies in the interval forced by the support radius. -/
theorem base_bound {a b c t F : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hf : |1-2*t| ≤ F) (hf' : π ≤ 2*√3*F)
    (hcon : π*t^2+(1-2*t)*(2*arcsin t) ≤ F*(2*t*√(1-t^2)))
    (hb : 2*t ≤ b) (hc : 1 ≤ c)
    (h₁ : arccos t ≤ a) (h₂ : a ≤ arccos t + π/3) (h₃ : 2*cos a ≤ b/c) :
    π*t^2 + (1-2*t)*argA a (b/c) ≤ F*(b*c*sin a) := by
  let u := arccos t
  have hu : u ∈ Ioo (0:ℝ) (π/2) :=
    ⟨arccos_pos.mpr ht.2,arccos_lt_pi_div_two.mpr ht.1⟩
  have he : cos u = t := cos_arccos (by linarith [ht.1]) ht.2.le
  have he' : sin u = √(1-t^2) := sin_arccos t
  have hx : π - 2*u = 2*arcsin t := by unfold u; rw [arccos]; ring
  have hu' : u+π/3 < π := by linarith [hu.2,pi_pos]
  have hl : 0 ≤ surplus t F u := by
    unfold surplus
    rw [angle_zero hu ht.1 he,hx,he']
    linarith only [hcon]
  have hr : 0 ≤ surplus t F (u+π/3) := by
    unfold surplus
    rw [angle_end hu ht.1 he, sin_add, sin_pi_div_three, cos_pi_div_three,he,he']
    have h₄ := mul_le_mul_of_nonneg_left hf' (sq_nonneg t)
    linarith only [h₄,hcon,congrArg (fun x => (1-2*t)*x) hx]
  have h := endpoint_test ht.1 hf hu.1 hu' he hl hr (show a ∈ Icc u (u+π/3) from ⟨h₁,h₂⟩)
  have hs := sin_pos_of_pos_of_lt_pi (hu.1.trans_le h₁) (h₂.trans_lt hu')
  have hca : cos a ≤ t :=
    (cos_le_cos_of_nonneg_of_le_pi hu.1.le (h₂.trans hu'.le) h₁).trans_eq he
  have hlen := contact_lengths hs ht.1 hf hb hc hca h₃
  unfold surplus at h
  linarith only [h,hlen]

end
end GlobalOptimality.Florian
