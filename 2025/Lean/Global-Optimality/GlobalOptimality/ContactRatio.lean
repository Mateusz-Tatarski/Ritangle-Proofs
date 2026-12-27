import GlobalOptimality.ContactPolynomial

/-! # Which contact triangle gives the larger contactRatio?

Write t for the small radius divided by the sum of the radii.
Set z = arccos (1-t) - arcsin t. The difference of the two contact
comparisons reduces to z cos z ≤ contactRatio t sin z.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section

set_option maxHeartbeats 1600000

/-- The sector density for a triangle of three pairwise tangent discs
where t is the repeated radius divided by the sum of the two radii. -/
def contactRatio (t : ℝ) : ℝ :=
  ((1-2*t)*arcsin t + π*t^2/2)/(t*√(1-t^2))

theorem contact_eq {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) :
    contactRatio t * (t * √(1-t^2)) = (1-2*t)*arcsin t + π*t^2/2 := by
  have hp := h.1
  have hq : 0 < 1-t^2 := by nlinarith [h.2]
  exact div_mul_cancel₀ _ (by positivity)

theorem density_lower {t : ℝ} (h : t ∈ Ioc (0:ℝ) (1/2)) :
    asinPrice t ≤ contactRatio t * √(1-t^2) := by
  have ht := h.1
  have he := contact_eq (show t ∈ Ioo (0:ℝ) 1 from ⟨ht,by linarith [h.2]⟩)
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold asinPrice
  linarith only [he,mul_le_mul_of_nonneg_left (asin_lower ⟨ht.le,h.2⟩)
    (show 0 ≤ 1-2*t by linarith [h.2])]

theorem density_price {t : ℝ} (h : t ∈ Ioc (0:ℝ) (1/2)) :
    ratioPrice (sinLower t) ≤ contactRatio t := by
  have hp := h.1
  have ht : t ∈ Icc (0:ℝ) (1/2) := ⟨hp.le,h.2⟩
  have hx : 0 ≤ sinLower t := by
    unfold sinLower
    have : 0 ≤ 1-t := by linarith [h.2]
    positivity
  have hy : sinLower t ≤ 1/3 := by
    unfold sinLower
    have : (1-2*t)^2 ≤ 1 := by nlinarith [h.2]
    exact (mul_le_mul (by nlinarith [sq_nonneg (t-1/2)] : t*(1-t) ≤ 1/4)
      (by linarith : 1+(1-2*t)^2/3 ≤ 4/3) (by positivity) (by norm_num)).trans (by norm_num)
  have hn : 0 ≤ ratioPrice (sinLower t) := by
    unfold ratioPrice
    nlinarith [mul_le_mul_of_nonneg_right upperCoeff_bounds.2 (sq_nonneg (sinLower t))]
  have hr : 0 < 1-t^2 := by nlinarith [h.2]
  apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hr)).mp
  exact (mul_le_mul_of_nonneg_left (cos_upper ht) hn).trans
    ((polynomial_contact ht).trans (density_lower h))

private theorem angle_estimate {t v : ℝ} (h : t ∈ Ioc (0:ℝ) (1/2))
    (hv : 0 ≤ v) (he : v^2 = 2*t*(1-t)*(1-v)) :
    arcsin v * √(1-v^2) ≤ contactRatio t * v := by
  have hp := h.1
  have hq := h.2
  have hu : 0 < 1-t := by linarith
  have hv1 : 0 ≤ 1-v := by
    by_contra! hc
    nlinarith only [he, sq_nonneg v, mul_neg_of_pos_of_neg (show 0 < 2*t*(1-t) by positivity) hc]
  have hm : (1-2*t)^2 * (1-v) = (1-2*v)*(1+v) := by linear_combination 2*he
  have hv2 : v ≤ 1/2 := by
    nlinarith [mul_nonneg (sq_nonneg (1-2*t)) hv1]
  have hlin : (1-2*t)^2 ≤ 3*(1-2*v) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1-v by linarith)).mp
    nlinarith only [hm,sq_nonneg (1-2*v)]
  have ht : sinLower t ≤ v^2 := by
    unfold sinLower
    linarith only [he,mul_le_mul_of_nonneg_left hlin (show 0 ≤ t*(1-t) by positivity)]
  have hlo : 0 ≤ sinLower t := by unfold sinLower; positivity
  have hc : 0 ≤ upperCoeff := by linarith [upperCoeff_bounds.1]
  have hupper := asin_upper (show v ∈ Icc (0:ℝ) (1/2) from ⟨hv,hv2⟩)
  have h' : 1-0.326*v^2-upperCoeff*v^4 ≤ ratioPrice (sinLower t) := by
    unfold ratioPrice
    rw [show v^4 = (v^2)^2 by ring]
    gcongr
  rw [mul_comm (contactRatio t)]
  exact hupper.trans (mul_le_mul_of_nonneg_left (h'.trans (density_price h)) hv)

theorem contact_order {t : ℝ} (h : t ∈ Ioc (0:ℝ) (1/2)) :
    contactRatio (1-t) ≤ contactRatio t := by
  let u := 1-t
  let c := √(1-t^2)
  let d := √(1-u^2)
  let z := arccos u - arcsin t
  have ht := h.1
  have ht' := h.2
  have hu : 0 < u := by unfold u; linarith
  have hu' : u < 1 := by unfold u; linarith
  have hs : t+u = 1 := by unfold u; ring
  have hc : c^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have hd : d^2 = 1-u^2 := sq_sqrt (by nlinarith)
  have hc' : 0 < c := sqrt_pos.mpr (by nlinarith)
  have hd' : 0 < d := sqrt_pos.mpr (by nlinarith)
  have hv : sin z = d*c-u*t := by
    unfold z
    rw [sin_sub,sin_arcsin (by linarith) (by linarith),cos_arccos (by linarith)
      (by linarith),sin_arccos,cos_arcsin]
  have hw : cos z = u*c+d*t := by
    unfold z
    rw [cos_sub,sin_arcsin (by linarith) (by linarith),cos_arccos (by linarith)
      (by linarith),sin_arccos,cos_arcsin]
  have hv' : 0 ≤ sin z := by
    rw [hv,sub_nonneg]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hc,hd]
    nlinarith
  have hve : sin z ^ 2 = 2*t*(1-t)*(1-sin z) := by
    rw [show 1-t = u from rfl,hv]
    linear_combination d^2*hc + (1-t^2)*hd - (1+t+u)*hs
  have hz := angle_estimate h hv' hve
  have hw' : 0 < cos z := by rw [hw]; positivity
  rw [arcsin_sin (by unfold z; linarith [arccos_nonneg u,arcsin_le_pi_div_two t])
    (by unfold z; linarith [arccos_le_pi_div_two.mpr hu.le, arcsin_nonneg.mpr ht.le]),
    show 1 - sin z ^ 2 = cos z ^ 2 by linarith [sin_sq_add_cos_sq z],sqrt_sq hw'.le] at hz
  have heq : (u*d-t*c)*cos z = (u-t)*sin z := by
    rw [hv,hw]
    linear_combination u*t*hd - u*t*hc + (u-t)*(d*c-u*t)*hs
  have h₀ := contact_eq (show t ∈ Ioo (0:ℝ) 1 from ⟨ht,by linarith⟩)
  have h₁ := contact_eq (show u ∈ Ioo (0:ℝ) 1 from ⟨hu,hu'⟩)
  have ha : arcsin u = π/2-z-arcsin t := by
    unfold z
    rw [arccos]
    ring
  rw [ha] at h₁
  change contactRatio t * (t*c) = _ at h₀
  change contactRatio u * (u*d) = _ at h₁
  have h₂ : contactRatio u * (u*d) - contactRatio t * (t*c) = (u-t)*z := by
    linear_combination h₁ - h₀ + (π/2*(u-t-1)+z+2*arcsin t)*hs
  have h₃ : (u-t)*z ≤ contactRatio t*(u*d-t*c) := by
    apply (mul_le_mul_iff_left₀ hw').mp
    rw [mul_assoc (contactRatio t),heq]
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ u-t by linarith)]
  apply (mul_le_mul_iff_left₀ (show 0 < u*d by positivity)).mp
  change contactRatio u * (u*d) ≤ _
  linarith only [h₂,h₃]

end
end GlobalOptimality.Florian
