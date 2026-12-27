import GlobalOptimality.ClassCounts

/-! # Exclusions from the counting and power-cell bounds

These arguments use the exact triangular packing fraction for the
largest class. The bound for two different radii also pays for the
middle class. The elementary unit-tile estimate handles sufficiently
large middle radii even without a sharp lattice count.
-/

namespace GlobalOptimality

noncomputable section

theorem delta_bounds :
    0.906899 ≤ Real.pi/(2*Real.sqrt 3) ∧ Real.pi/(2*Real.sqrt 3) ≤ 0.9069 := by
  refine ⟨?_, FinalDensity.triangular_fraction_le⟩
  rw [le_div_iff₀ (by positivity)]
  have hs : Real.sqrt 3 < 1.7320509 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  linarith [Real.pi_gt_d6]

theorem SiteCap.tile_relative {r L : ℝ} (hL : 0 < L) (hr : L ≤ r) :
    SiteCap r ((1+0.708/L)^2 * (Real.pi*r^2)) := by
  have hr' := hL.trans_le hr
  have hs : Real.sqrt (1/2) ≤ 0.708 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hu : 1 + 0.708/r ≤ 1 + 0.708/L :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hL hr) _
  refine (SiteCap.tile _ hr'.le).mono le_rfl ?_
  calc
    _ ≤ Real.pi * (r+0.708)^2 := by
      gcongr
    _ = (1 + 0.708/r)^2 * (Real.pi * r^2) := by field_simp
    _ ≤ _ := by gcongr

theorem SiteCap.large_middle {r : ℝ} (hr : 72 ≤ r) :
    SiteCap r (2 + 0.925 * (2*Real.sqrt 3*r^2)) := by
  refine (SiteCap.tile_relative (by norm_num) hr).mono le_rfl ?_
  have h : 1.73205 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h' : (1+0.708/72)^2 * Real.pi ≤ 0.925 * (2*Real.sqrt 3) := by
    linarith [Real.pi_lt_d6]
  linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg r)]

theorem SiteCap.outer {R : ℝ} (hR : 0 < R) :
    SiteCap R ((1.0006 + 0.2*(72/R)^2) * (Real.pi*R^2)) := by
  have hs : Real.sqrt (1/2) ≤ 0.708 := Real.sqrt_le_iff.mpr (by norm_num)
  refine (SiteCap.tile R hR.le).mono le_rfl ?_
  calc
    _ ≤ Real.pi*(R+0.708)^2 := by gcongr
    _ ≤ Real.pi*(1.0006*R^2 + 0.2*72^2) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      nlinarith [sq_nonneg (R-1180)]
    _ = _ := by field_simp

theorem sectorRatio_lower {x : ℝ} (hx : 0 < x) (h : x^2 ≤ 1/3) :
    1 + (4/15)*x^2 ≤ sectorRatio x := by
  refine le_trans ?_ (interface_ratio_lower hx)
  rw [le_div_iff₀ (by nlinarith [sq_nonneg (x^2)] : 0 < 1-x^2/3+x^4/5)]
  have h₁ : 1-x^2/3+x^4/5 ≤ 1-(4/15)*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+4/15*x^2 by positivity),
    sq_nonneg (4/15*x^2)]

namespace Classes
variable {A : Arrangement} (C : Classes A)

theorem sector_gain {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ C.r/C.R) :
    1 + (4/15)*(t^2/(1+2*t)) ≤
      sectorRatio (Real.sqrt (C.R*C.r^2/(C.R+2*C.r))/C.R) := by
  have hr := C.hs'
  have hR := C.hR
  have h : (Real.sqrt (C.R*C.r^2/(C.R+2*C.r))/C.R)^2 =
      (C.r/C.R)^2 / (1+2*(C.r/C.R)) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hu : C.r/C.R ≤ 1 := (div_le_one hR).mpr C.hrR.le
  have hv : 0 ≤ C.r/C.R := by positivity
  apply le_trans _ (sectorRatio_lower (by positivity) ?_)
  · rw [h]
    gcongr 1 + _ * ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr htr) (mul_nonneg ht hv)]
  · rw [h, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hv]

theorem strengthened_area {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ C.r/C.R) :
    2*Real.sqrt 3*C.r^2*C.J + (1 + (4/15)*(t^2/(1+2*t)))*C.Q ≤ 1 := by
  have h := C.two_packing
  rw [M, show (2*Real.sqrt 3/Real.pi)*(Real.pi*C.r^2*C.J) =
    2*Real.sqrt 3*C.r^2*C.J by field_simp] at h
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (C.sector_gain ht htr) C.Q_nonneg) _) h

theorem cap_density {k a b : ℝ}
    (hk : SiteCap C.s k)
    (hn : SiteCap C.r (k+a*(2*Real.sqrt 3*C.r^2)))
    (hN : SiteCap C.R (k+b*(Real.pi*C.R^2))) :
    1 ≤ k*A.discDensity + a*(2*Real.sqrt 3*C.r^2*C.J) + b*C.Q := by
  have h := C.coverage hk hn hN
  rw [← C.total, Q]
  linarith only [h]

/-- The large-middle argument of Section 7.2. The only inputs beyond
the packing inequality are the two translated-disc caps. -/
theorem exclude_large_middle (hscore : bound ≤ A.score) (hsmall : C.s < 1/Real.sqrt 2)
    (hn : SiteCap C.r (2 + 0.931*(2*Real.sqrt 3*C.r^2)))
    (hN : SiteCap C.R (1.000239*(Real.pi*C.R^2))) : False := by
  have h := C.cap_density (SiteCap.two hsmall) hn
    (hN.mono le_rfl (le_add_of_nonneg_left (by norm_num)))
  rw [← C.total] at h
  have hd := C.density_bound hscore
  have hp := C.area_bound
  have hq := C.packing
  linarith [delta_bounds.1, delta_bounds.2]

/-- On the unbounded range the translated-disc bound of Section 6
suffices for the 28-site exclusion. -/
theorem middle_of_discrepancy (hscore : bound ≤ A.score)
    (hR : 75 ≤ C.R) (hN : SiteCap C.R (Real.pi*C.R^2 + 0.2146*Real.pi*C.R)) :
    17/2 ≤ C.r^2 := by
  by_contra! hr
  have hsmall : C.s^2 < 17/2 := by nlinarith [C.hs, C.hsr, C.hs']
  have h := C.coverage (SiteCap.under_critical hsmall) (SiteCap.under_critical hr) hN
  have hK := C.nonneg.2.2
  have hd := C.density_le (by linarith [bound_gt])
  have hq : C.Q ≤ 0.9069 := C.packing.trans delta_bounds.2
  have hR' : 0 < C.R := C.hR
  have hp : 0.2146 * Real.pi * C.R * C.K ≤ (0.2146/75)*C.Q := by
    unfold Q
    linarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.pi*C.R*C.K by positivity)]
  unfold Q at hp hq
  linarith

/-- The interface-sector contribution compensates for the boundary
error in the site count on the unbounded range. -/
theorem exclude_very_large (hscore : bound ≤ A.score) (hsmall : C.s < 1/Real.sqrt 2)
    (hr : 72 ≤ C.r) (hR : 900 ≤ C.R) : False := by
  have h := C.cap_density (SiteCap.two hsmall) (SiteCap.large_middle hr)
    ((SiteCap.outer C.hR).mono le_rfl (le_add_of_nonneg_left (by norm_num)))
  rw [← C.total] at h
  have htr : 72/C.R ≤ C.r/C.R := div_le_div_of_nonneg_right hr C.hR.le
  have hx : 0 ≤ 72/C.R := by have := C.hR; positivity
  have ha := C.strengthened_area hx htr
  have hu : 72/C.R ≤ 0.08 := by
    rw [div_le_iff₀ C.hR]
    linarith
  have hp : 0.2*(72/C.R)^2 ≤ 0.925*(4/15)*((72/C.R)^2 / (1+2*(72/C.R))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (72/C.R))]
  linarith [C.density_bound hscore, C.packing, delta_bounds.1, delta_bounds.2,
    mul_le_mul_of_nonneg_right hp C.Q_nonneg]

/-- The comparable-radius case of Section 7.2 via two-radius packing. -/
theorem exclude_comparable (hscore : bound ≤ A.score)
    (hsmall : C.s < 1/Real.sqrt 2) (hrel : C.R ≤ 4*C.r)
    (hn : SiteCap C.r (2+0.931*(2*Real.sqrt 3*C.r^2)))
    (hN : SiteCap C.R (1.004*(Real.pi*C.R^2))) : False := by
  have h := C.cap_density (SiteCap.two hsmall) hn
    (hN.mono le_rfl (le_add_of_nonneg_left (by norm_num)))
  rw [← C.total] at h
  have htr : 1/4 ≤ C.r/C.R := by rw [le_div_iff₀ C.hR]; linarith
  have ha := C.strengthened_area (by norm_num) htr
  have hm : 0 ≤ 2*Real.sqrt 3*C.r^2*C.J :=
    mul_nonneg (by positivity) C.nonneg.2.1
  linarith [C.density_bound hscore, C.Q_nonneg, delta_bounds.1]

theorem exclude_large_of_discrepancy (hscore : bound ≤ A.score)
    (hsmall : C.s < 1/Real.sqrt 2) (hR : 900 ≤ C.R)
    (hn : SiteCap C.r (2+0.931*(2*Real.sqrt 3*C.r^2)))
    (hN : SiteCap C.R (Real.pi*C.R^2+0.2146*Real.pi*C.R)) : False := by
  refine C.exclude_large_middle hscore hsmall hn (hN.mono le_rfl ?_)
  have hp : 0 ≤ Real.pi*C.R := by have := C.hR; positivity
  linarith only [hp, mul_le_mul_of_nonneg_right hR hp]

end Classes
end
end GlobalOptimality
