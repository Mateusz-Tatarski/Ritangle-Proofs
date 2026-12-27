module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic

@[expose] public section

namespace GlobalOptimality

private theorem interval_weights {l r z : ℝ} (hl : l ≤ z) (hr : z ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ z=a*l+b*r := by
  rcases eq_or_lt_of_le (hl.trans hr) with he | hh
  · have hz : z = l := by linarith
    exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simpa using hz⟩
  · have hden : 0 < r-l := sub_pos.mpr hh
    refine ⟨(r-z)/(r-l), (z-l)/(r-l), div_nonneg (sub_nonneg.mpr hr) hden.le,
      div_nonneg (sub_nonneg.mpr hl) hden.le, ?_, ?_⟩
    · rw [← add_div, show r-z+(z-l)=r-l by ring, div_self hden.ne']
    · field_simp [hden.ne']
      ring

/-- A concave quadratic has an interval lower bound from its endpoints.
Used for the squared inflation multiplier. -/
theorem quadratic_endpoint_min {a b c l r z : ℝ} (hc : 0 ≤ c)
    (hl : l ≤ z) (hr : z ≤ r) :
    min (a+b*l-c*l^2) (a+b*r-c*r^2) ≤ a+b*z-c*z^2 := by
  obtain ⟨s,t,hs,ht,hst,hz⟩ := interval_weights hl hr
  let L := min (a+b*l-c*l^2) (a+b*r-c*r^2)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (a+b*l-c*l^2) (a+b*r-c*r^2)) hs
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (a+b*l-c*l^2) (a+b*r-c*r^2)) ht
  have hvar : s*l^2+t*r^2-z^2 = s*t*(l-r)^2 := by
    rw [hz]
    linear_combination -(s*l^2+t*r^2) * hst 
  have h₃ : 0 ≤ c*(s*l^2+t*r^2-z^2) := by
    rw [hvar]
    positivity
  change L ≤ _
  change s*L ≤ _ at h₁
  change t*L ≤ _ at h₂
  linarith [show s*L+t*L=L by rw [← add_mul,hst,one_mul],
    show s*(a+b*l-c*l^2)+t*(a+b*r-c*r^2) =
      a+b*z-c*(s*l^2+t*r^2) by
         rw [hz]
         linear_combination a * hst]

/-- The Euler interval estimate, expressed in the squared radius ratio.
The exponent 2/3 is concave on the nonnegative reals. -/
theorem euler_squared_endpoint_min {c e l r z : ℝ}
    (hc : 0 ≤ c) (h₀ : 0 ≤ l) (hl : l ≤ z) (hr : z ≤ r) :
    min (1+c*l^(2/3:ℝ)-e*l) (1+c*r^(2/3:ℝ)-e*r) ≤ 1+c*z^(2/3:ℝ)-e*z := by
  obtain ⟨s,t,hs,ht,hst,hz⟩ := interval_weights hl hr
  have hp : s*l^(2/3:ℝ)+t*r^(2/3:ℝ) ≤ z^(2/3:ℝ) := by
    have h := (Real.concaveOn_rpow (p := (2/3:ℝ)) (by norm_num) (by norm_num)).2
      (x := l) (y := r) h₀ (h₀.trans (hl.trans hr)) hs ht hst
    simpa only [smul_eq_mul, ← hz] using h
  let L := min (1+c*l^(2/3:ℝ)-e*l) (1+c*r^(2/3:ℝ)-e*r)
  have h₁ : s*L ≤ s*(1+c*l^(2/3:ℝ)-e*l) := mul_le_mul_of_nonneg_left (min_le_left ..) hs
  have h₂ : t*L ≤ t*(1+c*r^(2/3:ℝ)-e*r) := mul_le_mul_of_nonneg_left (min_le_right ..) ht
  change L ≤ _
  linarith [mul_le_mul_of_nonneg_left hp hc,
    show s*L+t*L=L by rw [← add_mul,hst,one_mul],
    show s*(1+c*l^(2/3:ℝ)-e*l)+t*(1+c*r^(2/3:ℝ)-e*r) =
      1+c*(s*l^(2/3:ℝ)+t*r^(2/3:ℝ))-e*z by
        conv_rhs => rw [hz]
        linear_combination hst]

theorem euler_endpoint_min {c e l r z : ℝ}
    (hc : 0 ≤ c) (h₀ : 0 ≤ l) (hl : l ≤ z) (hr : z ≤ r) :
    min (1+c*l^(4/3:ℝ)-e*l^2) (1+c*r^(4/3:ℝ)-e*r^2) ≤ 1+c*z^(4/3:ℝ)-e*z^2 := by
  have hs (x : ℝ) (hx : 0 ≤ x) : (x^2)^(2/3:ℝ) = x^(4/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have h := euler_squared_endpoint_min (e := e) hc (sq_nonneg l)
    (pow_le_pow_left₀ h₀ hl 2) (pow_le_pow_left₀ (h₀.trans hl) hr 2)
  rwa [hs l h₀, hs z (h₀.trans hl), hs r (h₀.trans (hl.trans hr))] at h

end GlobalOptimality

end
