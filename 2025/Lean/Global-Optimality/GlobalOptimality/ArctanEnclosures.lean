module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic

@[expose] public section

open Set

namespace GlobalOptimality

/-- Directed cubic truncation of arctan on the nonnegative reals. -/
theorem arctan_lower_cubic {x : ℝ} (hx : 0 ≤ x) :
    x-x^3/3 ≤ Real.arctan x := by
  let f := fun t : ℝ => Real.arctan t-(t-t^3/3)
  have hder (t : ℝ) : HasDerivAt f (1/(1+t^2)-(1-t^2)) t := by
    unfold f
    convert (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub
      (((hasDerivAt_id t).pow 3).div_const 3)) using 1
    · rfl
    · norm_num [id]
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) 
    · exact (continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)).continuousOn
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hder t).deriv]
      have he : 1/(1+t^2)-(1-t^2) = t^4/(1+t^2) := by field_simp; ring
      rw [he]
      positivity
  have h := hm (mem_Ici.mpr le_rfl) hx hx
  simpa [f, sub_nonneg] using h

/-- Directed quintic truncation used for the interface-sector cost. -/
theorem arctan_upper_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x-x^3/3+x^5/5 := by
  let f := fun t : ℝ => t-t^3/3+t^5/5-Real.arctan t
  have hder (t : ℝ) : HasDerivAt f (1-t^2+t^4-1/(1+t^2)) t := by
    unfold f
    convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).add
      (((hasDerivAt_id t).pow 5).div_const 5)).sub (Real.hasDerivAt_arctan t) using 1
    · rfl
    · norm_num [id]
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)).continuousOn
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hder t).deriv]
      have he : 1-t^2+t^4-1/(1+t^2) = t^6/(1+t^2) := by field_simp; ring
      rw [he]
      positivity
  have h := hm (mem_Ici.mpr le_rfl) hx hx
  simpa [f, sub_nonneg] using h

/-- The rational polynomial lower bound on x/arctan(x), for x>0. -/
theorem interface_ratio_lower {x : ℝ} (hx : 0 < x) :
    1/(1-x^2/3+x^4/5) ≤ x/Real.arctan x := by
  have hatan : 0 < Real.arctan x := Real.arctan_pos.mpr hx
  have hupper := arctan_upper_quintic hx.le
  have hprod : Real.arctan x ≤ x*(1-x^2/3+x^4/5) := by
    linarith only [hupper,show x*(1-x^2/3+x^4/5)=x-x^3/3+x^5/5 by ring]
  have hpol : 0 < 1-x^2/3+x^4/5 := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hx.le hn
    linarith
  exact (div_le_div_iff₀ hpol hatan).2 (by simpa [mul_comm] using hprod)

end GlobalOptimality

end
