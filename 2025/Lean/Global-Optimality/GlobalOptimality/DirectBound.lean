import GlobalOptimality.CollarBound
import GlobalOptimality.DirectRepairs
import GlobalOptimality.CollarRatio
import GlobalOptimality.RatioCertificates

/-! # The direct part of the two-site exclusion

For the direct intervals no modification of the middle discs is necessary.
Use the collar in the original packing, or use the one-eighth comparison
if the radii are comparable.
-/

namespace GlobalOptimality.Candidate

open Real Repairs

variable {A : Arrangement} (C : Candidate A)

theorem two_ratio (disc : BoundedCounts) (hfl : FlorianEighth)
    (hs : bound ≤ A.score) (hsmall : C.classes.s < 1/√2)
    (hur : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) :
    8*C.classes.r ≤ C.classes.R := by
  by_contra! h
  have hR : 75 ≤ C.classes.R := C.radius_lower
  have hu : C.classes.R < 900 := by
    rcases hur with hr|hr
    · nlinarith
    · exact hr.1
  have h1 : C.classes.s < 1 :=
    hsmall.trans (by rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num)
  have h2 : SiteCap C.classes.s (4:ℕ) := by simpa using SiteCap.small h1
  exact C.classes.comparable_test (l := 1.023) hs h2
    (ratio_cap disc MeshCount.ratioMesh (by linarith) (C.classes.hrR.trans hu)
      (k := 4) (rate := 321384) (by decide) (by norm_num) (by norm_num))
    (C.classes.outer_site_cap disc hR hu) hR
    ((hfl A C.classes h.le).trans florian_eighth) (by norm_num) (by norm_num)

theorem direct_exclusion (hs : bound ≤ A.score) (hsmall : C.classes.s < 1/√2)
    (hr : 581/64 < C.classes.r^2) (h8 : 8*C.classes.r ≤ C.classes.R)
    (hc : SiteCap C.classes.R (π*C.classes.R^2 + 0.2146*π*C.classes.R))
    (hd : Direct C) : False := by
  let c := C.classes
  have hpos : 0 < c.R := c.hR
  have hr3 : 3 < c.r := by change 581/64 < c.r^2 at hr; nlinarith [c.hs']
  have hcov := c.coverage (SiteCap.two hsmall) hd hc
  have hp := C.collar Collar.two_large h8
  change 2*√3*c.r^2*c.J + (1+c.collarGain)*c.Q ≤ 1 at hp
  have hgain : 0.45/c.R ≤ c.collarGain := by
    unfold Classes.collarGain
    split <;> apply (div_le_div_iff_of_pos_right hpos).mpr <;> linarith
  have hbonus : 0.45*π*c.R*c.K ≤ c.collarGain*c.Q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hgain c.Q_nonneg)
    unfold Classes.Q
    field_simp
  have hQ := c.packing
  have hD := c.density_bound hs
  rw [add_mul, one_mul] at hp
  unfold Classes.Q at hQ hbonus hp
  change 1 ≤ 2*c.S + (2+(14/15-0.000006)*(2*√3*c.r^2))*c.J +
    (π*c.R^2+0.2146*π*c.R)*c.K at hcov
  have hn : 0 ≤ π*c.R*c.K := mul_nonneg (by positivity) c.nonneg.2.2
  linarith only [hQ,hD,hp,hcov,hbonus,hn,delta_bounds.2,c.nonneg.2.2]

/-- Only the marked rows need a local repair plan. -/
theorem remaining_two (disc : BoundedCounts) (hfl : FlorianEighth) (hw : WeightedChecks)
    (hs : bound ≤ A.score) (hsmall : C.classes.s < 1/√2)
    (hr : 581/64 < C.classes.r^2)
    (hur : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R))
    (hc : SiteCap C.classes.R (π*C.classes.R^2 + 0.2146*π*C.classes.R)) : False := by
  by_cases hd : Direct C
  · exact C.direct_exclusion hs hsmall hr (C.two_ratio disc hfl hs hsmall hur) hc hd
  have hr' : C.classes.r^2 < 100 := lt_of_not_ge (fun h => hd (direct_large h))
  obtain ⟨F,S,iF,iS,⟨L⟩⟩ := hw.existsPlan C hsmall hr hr' hd
  apply L.exclude hs
  unfold exteriorRate
  split
  · next h => exact disc.arc C.radius_lower h
  · apply hc.mono le_rfl
    linarith

end GlobalOptimality.Candidate
