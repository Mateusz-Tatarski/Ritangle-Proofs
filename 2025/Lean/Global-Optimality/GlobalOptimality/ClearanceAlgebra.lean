module

public import GlobalOptimality.Basic
public import GlobalOptimality.Endpoints

@[expose] public section

namespace GlobalOptimality

/-- Algebraic conclusion of the tangent-triple radius test. Here b is the
sum of the two radial gap terms in the geometric argument. -/
theorem radius_cap_of_tangent_triple {r s b : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hs : b < s)
    (h : Real.sqrt (2*r*s+r^2) ≤ r+b) :
    r ≤ b^2/(2*(s-b)) := by
  have hnonneg : 0 ≤ 2*r*s+r^2 := by
    have hs' : 0 ≤ s := hb.trans hs.le
    positivity
  have hsquare := Real.sq_sqrt hnonneg
  have hsqle := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  apply (le_div_iff₀ (by linarith : 0 < 2*(s-b))).2
  nlinarith

/-- The clearance constant b is below the smallest radius once s exceeds
four times the common enlargement radius. -/
theorem gap_term_lt {s h : ℝ} (hh : 0 ≤ h) (hs : 4*h < s) :
    h+Real.sqrt (2*s*h+h^2) < s := by
  have hs' : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hsq := Real.sq_sqrt (show 0 ≤ 2*s*h+h^2 by positivity)
  have hn := Real.sqrt_nonneg (2*s*h+h^2)
  by_contra! hbad
  have hh' : 0 < s-h := by linarith
  have hp := pow_le_pow_left₀ hh'.le (show s-h ≤ Real.sqrt (2*s*h+h^2) by linarith) 2
  nlinarith [mul_pos hs' (show 0 < s-4*h by linarith)]

/-- The exact reciprocal-radius expression for the squared inflation
factor. -/
theorem inflation_identity (r b h : ℝ) (hr : 0 < r) :
    ((r+b)^2-(b+h)^2)/r^2 =
      1+2*b*r⁻¹-(2*b*h+h^2)*(r⁻¹)^2 := by
  field_simp [hr.ne']
  ring

/-- A uniform inflation bound using the two reciprocal-radius endpoints. -/
theorem inflation_on_box {r b h lo hi : ℝ} (hr : 0 < r)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hlo : lo ≤ r⁻¹) (hhi : r⁻¹ ≤ hi) :
    min (1+2*b*lo-(2*b*h+h^2)*lo^2) (1+2*b*hi-(2*b*h+h^2)*hi^2) ≤
      ((r+b)^2-(b+h)^2)/r^2 := by
  rw [inflation_identity r b h hr]
  exact quadratic_endpoint_min (by positivity) hlo hhi

theorem grid_covering_radius_le_rational : Real.sqrt (1/2) ≤ (707107:ℝ)/1000000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have h := Real.sqrt_nonneg (1/2)
  nlinarith

/-- The rational enlargement used by the interval computation covers
every point of the plane. -/
theorem Arrangement.rational_enlarged_cover (A : Arrangement) (z : ℂ) :
    ∃ (i : Fin A.orbitCount) (a b : ℤ),
      dist z (A.centre i + (a:ℂ)*A.u + (b:ℂ)*A.v) ≤
        A.radius i + (707107:ℝ)/1000000 := by
  obtain ⟨i,a,b,h⟩ := A.enlarged_cover z
  exact ⟨i,a,b,h.trans (add_le_add_right grid_covering_radius_le_rational _)⟩

end GlobalOptimality

end
