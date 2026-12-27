module

public import GlobalOptimality.Basic

@[expose] public section

namespace GlobalOptimality

private theorem sqrt_add_sq_le {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.sqrt (r^2+x) ≤ r+x/(2*r) := by
  have hden : 0 < 2*r := by positivity
  have hy : 0 ≤ x/(2*r) := div_nonneg hx hden.le
  have hid := div_mul_cancel₀ x hden.ne'
  have hsq := Real.sq_sqrt (show 0 ≤ r^2+x by positivity)
  by_contra! hh
  have hlt := pow_lt_pow_left₀ hh (by positivity : 0 ≤ r+x/(2*r)) (by decide : 2 ≠ 0)
  nlinarith [sq_nonneg (x/(2*r))]

/-- Upper clearance estimate for a site on an outer horizontal row.
The point has coordinate (x,r+gap) relative to the largest centre. -/
theorem outer_row_height {r gap x : ℝ} (hr : 0 < r) (hg : 0 ≤ gap) :
    dist (point x (r+gap)) 0-r ≤ gap+x^2/(2*r) := by
  have hp : point 0 0 = 0 := by apply Complex.ext <;> rfl
  have hs : dist (point x (r+gap)) 0 ^ 2 = (r+gap)^2+x^2 := by
    rw [← hp, dist_point_sq]
    ring
  have hnorm : dist (point x (r+gap)) 0 = Real.sqrt ((r+gap)^2+x^2) := by
    rw [← hs, Real.sqrt_sq dist_nonneg]
  rw [hnorm]
  have h := sqrt_add_sq_le (show 0 < r+gap by positivity) (sq_nonneg x)
  have hdiv : x^2/(2*(r+gap)) ≤ x^2/(2*r) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  linarith

/-- Clearance estimate on the inner row, where a site is offset by j from
the right-hand intersection with the original large circle. -/
theorem inner_row_height {r d j : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (hdr : d ≤ r) (hj : 0 ≤ j) :
    dist (point (Real.sqrt (2*r*d-d^2)+j) (r-d)) 0-r ≤
      j*Real.sqrt (2*d/r)+j^2/(2*r) := by
  have hdisc : 0 ≤ 2*r*d-d^2 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hdr), sq_nonneg d]
  let w := Real.sqrt (2*r*d-d^2)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hwsq : w^2 = 2*r*d-d^2 := Real.sq_sqrt hdisc
  have hp : point 0 0 = 0 := by apply Complex.ext <;> rfl
  have hsquared : dist (point (w+j) (r-d)) 0 ^ 2 = r^2+(2*w*j+j^2) := by
    rw [← hp, dist_point_sq]
    nlinarith
  have hnorm : dist (point (w+j) (r-d)) 0 = Real.sqrt (r^2+(2*w*j+j^2)) := by
    rw [← hsquared, Real.sqrt_sq dist_nonneg]
  have h := sqrt_add_sq_le hr (show 0 ≤ 2*w*j+j^2 by positivity)
  have hroot : w/r ≤ Real.sqrt (2*d/r) := by
    have hprod : 0 ≤ 2*d/r := by positivity
    have hh := Real.sq_sqrt hprod
    by_contra! hn
    have hz := pow_lt_pow_left₀ hn (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [hh] at hz
    rw [div_pow] at hz
    have hz' := (div_lt_div_iff₀ hr (sq_pos_of_pos hr)).1 hz
    nlinarith [mul_nonneg (sq_nonneg d) hr.le]
  change dist (point (w+j) (r-d)) 0-r ≤ _
  rw [hnorm]
  have he : (2*w*j+j^2)/(2*r) = j*(w/r)+j^2/(2*r) := by
    field_simp
  linarith [he, mul_le_mul_of_nonneg_left hroot hj]

end GlobalOptimality

end
