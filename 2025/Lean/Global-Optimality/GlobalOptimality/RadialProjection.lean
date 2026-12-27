module

public import GlobalOptimality.RowExclusion

@[expose] public section

namespace GlobalOptimality

noncomputable def radialProjection (R : ℝ) (z : ℂ) : ℂ :=
  ((R / ‖z‖ : ℝ) : ℂ) * z

private theorem radialProjection_re (R : ℝ) (z : ℂ) :
    (radialProjection R z).re = (R/‖z‖)*z.re := by
  simp [radialProjection, Complex.mul_re]

private theorem radialProjection_im (R : ℝ) (z : ℂ) :
    (radialProjection R z).im = (R/‖z‖)*z.im := by
  simp [radialProjection, Complex.mul_im]

private theorem norm_sq_coordinates (x : ℂ) : ‖x‖^2 = x.re^2+x.im^2 := by
  simpa using dist_sq_coordinates x 0

theorem radial_projection_identity (R : ℝ) (c z : ℂ) (hz : 0 < ‖z‖) :
    ‖z‖ * dist c (radialProjection R z)^2 =
      (‖z‖-R)*‖c‖^2 + R*dist c z^2 + R*‖z‖*(R-‖z‖) := by
  rw [dist_sq_coordinates c (radialProjection R z), radialProjection_re,
    radialProjection_im, dist_sq_coordinates c z, norm_sq_coordinates c]
  field_simp [hz.ne']
  linear_combination (‖z‖*R-R^2) * norm_sq_coordinates z

/-- Clearance bound for a shrunken radius-b owner of a site z, outside a
central radius-r disc. The reference point lies on radius r+b. -/
theorem shrunken_radial_error {r b e : ℝ} {c z : ℂ}
    (hr : 0 < r) (he : 0 ≤ e) (heb : e ≤ b)
    (hz : ‖z‖ = r+e) (hc : r+b ≤ ‖c‖) (hcover : dist c z ≤ b) :
    dist c (radialProjection (r+b) z)^2 ≤ ((r+b)/(r+e))*(2*b*e-e^2) := by
  have hZ : 0 < r+e := by linarith
  have hR : 0 ≤ r+b := by linarith
  have hcs := pow_le_pow_left₀ hR hc 2
  have hds := pow_le_pow_left₀ dist_nonneg hcover 2
  have hterm₁ := mul_le_mul_of_nonpos_left hcs (show r+e-(r+b) ≤ 0 by linarith)
  have hterm₂ := mul_le_mul_of_nonneg_left hds hR
  have hid := radial_projection_identity (r+b) c z (hz.symm ▸ hZ)
  rw [hz] at hid
  rw [mul_comm ((r+b)/(r+e)), ← mul_div_assoc]
  apply (le_div_iff₀ hZ).2
  nlinarith

/-- Squared distances after radial projection onto a common radius. -/
theorem radial_projection_pair_identity (R : ℝ) (x y : ℂ)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    (‖x‖*‖y‖)*dist (radialProjection R x) (radialProjection R y)^2 =
      R^2*(dist x y^2-(‖x‖-‖y‖)^2) := by
  rw [dist_sq_coordinates (radialProjection R x) (radialProjection R y),
    radialProjection_re, radialProjection_re, radialProjection_im, radialProjection_im,
    dist_sq_coordinates x y]
  field_simp [hx.ne',hy.ne']
  linear_combination
    (-R^2 * ‖y‖^2 + R^2 * ‖x‖*‖y‖) * norm_sq_coordinates x +
    (-R^2 * ‖x‖^2 + R^2 * ‖x‖*‖y‖) * norm_sq_coordinates y

/-- Radial projection of sites outside a common radius expands their
distance by at most the ratio of the projection radius to that radius. -/
theorem radial_projection_dist_le {r R : ℝ} {x y : ℂ}
    (hr : 0 < r) (hR : 0 ≤ R) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    dist (radialProjection R x) (radialProjection R y) ≤ (R/r)*dist x y := by
  let d := dist (radialProjection R x) (radialProjection R y)
  have hd : 0 ≤ d := dist_nonneg
  have hprod := mul_le_mul hx hy hr.le (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg d)
  have hdiff := mul_nonneg (sq_nonneg R) (sq_nonneg (‖x‖-‖y‖))
  have hid := radial_projection_pair_identity R x y (hr.trans_le hx) (hr.trans_le hy)
  change (‖x‖*‖y‖)*d^2 = _ at hid
  have hs : (r*d)^2 ≤ (R*dist x y)^2 := by nlinarith
  have hrd : 0 ≤ r*d := mul_nonneg hr.le hd
  have hRd : 0 ≤ R*dist x y := mul_nonneg hR dist_nonneg
  have hh : r*d ≤ R*dist x y := by
    by_contra! hc
    linarith [pow_lt_pow_left₀ hc hRd (by decide : 2 ≠ 0)]
  change d ≤ _
  rw [mul_comm (R/r), ← mul_div_assoc]
  exact (le_div_iff₀ hr).2 (by linarith)

/-- Upper bound on the deviation from the projected reference point,
uniform in the actual largest radius above r₀. -/
theorem shrunken_radial_error_uniform {r₀ r b e : ℝ} {c z : ℂ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (he : 0 ≤ e) (heb : e ≤ b)
    (hz : ‖z‖ = r+e) (hc : r+b ≤ ‖c‖) (hcover : dist c z ≤ b) :
    dist c (radialProjection (r+b) z) ≤ Real.sqrt ((1+b/r₀)*e*(2*b-e)) := by
  have hr' := hr₀.trans_le hr
  have hb := he.trans heb
  have hR : 0 ≤ r+b := by positivity
  have hfactor₁ : (r+b)/(r+e) ≤ (r+b)/r :=
    div_le_div_of_nonneg_left hR hr' (by linarith)
  have hfactor₂ : (r+b)/r ≤ 1+b/r₀ := by
    rw [add_div, div_self hr'.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left hb hr₀ hr) 1
  have horig := shrunken_radial_error hr' he heb hz hc hcover
  have hnonneg : 0 ≤ e*(2*b-e) := mul_nonneg he (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (hfactor₁.trans hfactor₂) hnonneg
  have hsq : dist c (radialProjection (r+b) z)^2 ≤ (1+b/r₀)*e*(2*b-e) := by
    linarith [show (2*b*e-e^2) = e*(2*b-e) by ring,
      show (1+b/r₀)*(e*(2*b-e)) = (1+b/r₀)*e*(2*b-e) by ring]
  calc
    dist c (radialProjection (r+b) z) =
        Real.sqrt (dist c (radialProjection (r+b) z)^2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- If the uniform error test succeeds, two sites at distance at most one
cannot have distinct owners of radius at least b. The lower bound r₀ is
the candidate largest-radius cutoff being tested. -/
theorem row_adjacent_same_owner {r₀ r b e f T U : ℝ} {x y c d : ℂ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (he : 0 ≤ e) (hf : 0 ≤ f)
    (heb : e ≤ b) (hfb : f ≤ b)
    (hx : ‖x‖ = r+e) (hy : ‖y‖ = r+f)
    (hxy : dist x y ≤ 1)
    (hT : b ≤ T) (hU : b ≤ U)
    (hxc : dist x c ≤ T) (hyd : dist y d ≤ U)
    (hc : r+T ≤ ‖c‖) (hd : r+U ≤ ‖d‖)
    (hcut : 1+b/r₀ + Real.sqrt ((1+b/r₀)*e*(2*b-e)) +
      Real.sqrt ((1+b/r₀)*f*(2*b-f)) < 2*b) :
    ¬ (T+U ≤ dist c d) := by
  intro hsep
  have hb := he.trans heb
  obtain ⟨c',hc',hxc'⟩ := shrink_toward c x hb hT (le_refl (0:ℝ)) (by simpa using hxc)
  obtain ⟨d',hd',hyd'⟩ := shrink_toward d y hb hU (le_refl (0:ℝ)) (by simpa using hyd)
  have hnormc : r+b ≤ ‖c'‖ := by
    have h := norm_le_insert' c c'
    rw [← dist_eq_norm c c', dist_comm c c'] at h
    linarith
  have hnormd : r+b ≤ ‖d'‖ := by
    have h := norm_le_insert' d d'
    rw [← dist_eq_norm d d', dist_comm d d'] at h
    linarith
  have hEC := shrunken_radial_error_uniform hr₀ hr he heb hx hnormc
    (by simpa [dist_comm] using hxc')
  have hED := shrunken_radial_error_uniform hr₀ hr hf hfb hy hnormd
    (by simpa [dist_comm] using hyd')
  have hr' := hr₀.trans_le hr
  have hproj := radial_projection_dist_le hr' (show 0 ≤ r+b by positivity)
    (x := x) (y := y) (by rw [hx]; linarith) (by rw [hy]; linarith)
  have hR : 0 ≤ (r+b)/r := by positivity
  have hratio : (r+b)/r ≤ 1+b/r₀ := by
    rw [add_div, div_self hr'.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left hb hr₀ hr) 1
  have hproj' : dist (radialProjection (r+b) x) (radialProjection (r+b) y) ≤ 1+b/r₀ :=
    hproj.trans ((by simpa using mul_le_mul_of_nonneg_left hxy hR : _ ≤ (r+b)/r).trans hratio)
  have hsep' := shrink_preserves_separation hsep hc' hd'
  exact shrunken_neighbours_impossible hsep' hEC (by simpa [dist_comm] using hED) hproj'
    (by linarith)

end GlobalOptimality

end
