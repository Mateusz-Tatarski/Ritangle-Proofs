import GlobalOptimality.CandidateRanges
import GlobalOptimality.PackingRates
import GlobalOptimality.StripClearance

/-! # Packing tests accompanying the straight-row bounds -/

namespace GlobalOptimality
noncomputable section

namespace Classes
variable {A : Arrangement} (C : Classes A)

/-- A two-class density test with a linear gain on the boundary
of a large disc. The cap for a middle disc is expressed per squared
radius in units of the triangular packing denominator. -/
theorem collar_test {k μ γ g a U : ℝ} (hscore : bound ≤ A.score)
    (hk : SiteCap C.s k) (hn : SiteCap C.r (k+μ*(2*Real.sqrt 3*C.r^2)))
    (hN : SiteCap C.R (Real.pi*C.R^2+0.54*C.R))
    (hU : C.R ≤ U) (hg : 0 ≤ g)
    (hpack : 2*Real.sqrt 3*(C.R+g)^2*C.K ≤ 1)
    (harea : 2*Real.sqrt 3*C.r^2*C.J + (1+γ)*C.Q ≤ 1)
    (hμ : 0 ≤ μ) (ha : a ≤ γ*μ-0.172/C.R) (ha' : 0 ≤ 1-μ-a)
    (ht : k/322 + μ + (1-μ-a)*0.9069*(U/(U+g))^2 < 1) : False := by
  have hR := C.hR
  have hK := C.nonneg.2.2
  have hQ := C.Q_nonneg
  have hD := C.density_le (by linarith [bound_gt])
  have hcov := C.coverage hk hn hN
  have hb := FinalDensity.packing_bound hK hR hU hg hpack
  have hp : 0.54*C.R*C.K ≤ 0.172/C.R*C.Q := by
    unfold Q
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    have h : 0.54 ≤ 0.172 * Real.pi := by linarith [Real.pi_gt_d6]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ C.R^2*C.K by positivity)]
  have hd := mul_le_mul_of_nonneg_left hD hk.nonneg
  have h₁ := mul_le_mul_of_nonneg_left harea hμ
  have h₂ := mul_le_mul_of_nonneg_right ha hQ
  have h₃ := mul_le_mul_of_nonneg_left hb ha'
  unfold Q at h₁ h₂ hp
  linarith only [hcov, hd, h₁, h₂, h₃, hp, ht, mul_nonneg hk.nonneg hK]

/-- An outer bound for the middle-disc comparison when the radius
ratio is at least one eighth. -/
theorem comparable_test {k l : ℝ} (hs : bound ≤ A.score)
    (hk : SiteCap C.s k) (hn : SiteCap C.r (k+l*(Real.pi*C.r^2)))
    (hN : SiteCap C.R (Real.pi*C.R^2+0.54*C.R)) (hR : 75 ≤ C.R)
    (harea : C.M+C.Q ≤ 0.960) (hl : 1+0.172/75 ≤ l) (h : k/322+l*0.960 < 1) :
    False := by
  have hD := C.density_le (by linarith [bound_gt])
  have hcov := C.coverage hk hn hN
  have hK := C.nonneg.2.2
  have hR' := C.hR
  have hp : 0.54*C.R*C.K ≤ (l-1)*C.Q := by
    have h₁ : 0.54 ≤ (l-1)*(Real.pi*C.R) := by
      have hp : 3.141592*75 ≤ Real.pi*C.R :=
        mul_le_mul Real.pi_gt_d6.le hR (by norm_num) Real.pi_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ l-1 by linarith)]
    unfold Q
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ C.R*C.K by positivity)]
  have ha := mul_le_mul_of_nonneg_left harea (show 0 ≤ l by linarith)
  unfold M Q at ha
  unfold Q at hp
  linarith only [hcov, hp, ha, mul_le_mul_of_nonneg_left hD hk.nonneg,
    mul_nonneg hk.nonneg hK, h]

def collarGain := if 12*C.r ≤ C.R then 0.22*C.r/C.R else 0.16*C.r/C.R

theorem collar_gain_lower {μ z L U a : ℝ} (hμ : 0 ≤ μ) (hz : z ≤ C.r)
    (hL : 0 < L) (hR : L ≤ C.R) (hU : C.R ≤ U)
    (h₁ : 0 ≤ 0.22*z*μ-0.172) (h₂ : a ≤ (0.22*z*μ-0.172)/U)
    (h₃ : a ≤ 0.16*μ/12-0.172/L) : a ≤ C.collarGain*μ-0.172/C.R := by
  have hp := C.hR
  unfold collarGain
  split
  · rw [div_mul_eq_mul_div, ← sub_div]
    exact h₂.trans ((div_le_div_of_nonneg_left h₁ hp hU).trans
      (div_le_div_of_nonneg_right (by gcongr) hp.le))
  · rename_i h
    have h₄ : 0.16*μ/12 ≤ 0.16*C.r/C.R*μ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hp]
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hμ]
    exact h₃.trans (sub_le_sub h₄ (div_le_div_of_nonneg_left (by norm_num) hL hR))

theorem clearance_701 (hR : 200 ≤ C.R) (hs : ∀ i, 0.707 ≤ A.radius i) :
    2*Real.sqrt 3*(C.R+0.701)^2*C.K ≤ 1 := by
  apply A.large_packing C.hR (by norm_num)
  intro d e hd he hne
  have h := A.large_gap hR hs hd he hne
  nlinarith [dist_nonneg (x := d.position) (y := e.position)]

/-- The first packing test of Section 10.2. -/
theorem radius_25 (hscore : bound ≤ A.score) (hsmall : C.s < 1)
    (hR : 460 ≤ C.R) (hR' : C.R ≤ 900)
    (hs : ∀ i, 0.707 ≤ A.radius i)
    (hN : SiteCap C.R (Real.pi*C.R^2+0.54*C.R))
    (hn : 25 ≤ C.r → SiteCap C.r (4+0.9151*(2*Real.sqrt 3*C.r^2)))
    (harea : 2*Real.sqrt 3*C.r^2*C.J + (1+C.collarGain)*C.Q ≤ 1) :
    C.r < 25 := by
  by_contra! hr
  have ha := C.collar_gain_lower (μ := 0.9151) (a := 0.0054)
    (by norm_num) hr (by norm_num) hR hR' (by norm_num) (by norm_num) (by norm_num)
  exact C.collar_test hscore (SiteCap.small hsmall) (hn hr) hN hR' (by norm_num)
    (C.clearance_701 (by linarith) hs) harea (by norm_num) ha (by norm_num) (by norm_num)

theorem radius_20 (hscore : bound ≤ A.score) (hsmall : C.s < 1.118)
    (hR : 235 ≤ C.R) (hR' : C.R ≤ 460)
    (hs : ∀ i, 0.707 ≤ A.radius i)
    (hN : SiteCap C.R (Real.pi*C.R^2+0.54*C.R))
    (hn : 20 ≤ C.r → SiteCap C.r (5+0.91562*(2*Real.sqrt 3*C.r^2)))
    (harea : 2*Real.sqrt 3*C.r^2*C.J + (1+C.collarGain)*C.Q ≤ 1) :
    C.r < 20 := by
  by_contra! hr
  have hk : SiteCap C.s 5 := by
    intro c
    exact_mod_cast MeshCount.card_le_5 (c := c) (r := C.s) (by nlinarith [C.hs])
  have ha := C.collar_gain_lower (μ := 0.91562) (a := 0.00838)
    (by norm_num) hr (by norm_num) hR hR' (by norm_num) (by norm_num) (by norm_num)
  exact C.collar_test hscore hk (hn hr) hN hR' (by norm_num)
    (C.clearance_701 (by linarith) hs) harea (by norm_num) ha (by norm_num) (by norm_num)

theorem radius_14 (hscore : bound ≤ A.score) (hsmall : C.s < 1)
    (hR : 75 ≤ C.R) (hR' : C.R ≤ 460)
    (hpack : 2*Real.sqrt 3*(C.R+0.69)^2*C.K ≤ 1)
    (hN : SiteCap C.R (Real.pi*C.R^2+0.54*C.R))
    (hn : 14 ≤ C.r → SiteCap C.r (4+0.920*(2*Real.sqrt 3*C.r^2)))
    (harea : 2*Real.sqrt 3*C.r^2*C.J + (1+C.collarGain)*C.Q ≤ 1) :
    C.r < 14 := by
  by_contra! hr
  have ha := C.collar_gain_lower (μ := 0.920) (a := 0.00578)
    (by norm_num) hr (by norm_num) hR hR' (by norm_num) (by norm_num) (by norm_num)
  exact C.collar_test hscore (SiteCap.small hsmall) (hn hr) hN hR' (by norm_num)
    hpack harea (by norm_num) ha (by norm_num) (by norm_num)

theorem outer_middle_rate (disc : BoundedCounts) (hr : 75 ≤ C.r)
    (hR : C.R < 900) :
    SiteCap C.r (4+0.9151*(2*Real.sqrt 3*C.r^2)) := by
  apply (disc.small hr (C.hrR.trans hR)).mono le_rfl
  have hs : 1.73205 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h₁ : 3.141592 + 0.54/75 ≤ 0.9151*(2*Real.sqrt 3) := by linarith
  have h₂ := mul_le_mul_of_nonneg_right hr C.hs'.le
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg C.r)]

theorem outer_site_cap (disc : BoundedCounts) (hR : 75 ≤ C.R) (hu : C.R < 900) :
    SiteCap C.R (Real.pi*C.R^2+0.54*C.R) :=
  (disc.small hR hu).mono le_rfl
    (add_le_add_left (mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg _)) _)

end Classes

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

theorem upper_460 (disc : BoundedCounts) (hscore : bound ≤ A.score)
    (h : C.StraightBounds)
    (harea : 2*Real.sqrt 3*C.classes.r^2*C.classes.J +
      (1+C.classes.collarGain)*C.classes.Q ≤ 1) : C.classes.R < 460 := by
  by_contra! hR
  have hn (hr : 25 ≤ C.classes.r) :
      SiteCap C.classes.r (4+0.9151*(2*Real.sqrt 3*C.classes.r^2)) := by
    by_cases hr' : C.classes.r < 75
    · exact SiteCap.packing_25 hr hr'
    exact C.classes.outer_middle_rate disc (le_of_not_gt hr') h.upper
  exact (h.beyond460 hR).not_ge (C.classes.radius_25 hscore (h.from460 hR)
    hR h.upper.le (C.s_lower h.minimum)
    (C.classes.outer_site_cap disc C.radius_lower h.upper) hn harea).le

/-- The estimates of Section 10.2 below 460. An intermediate
small radius at or above one can only persist to 235. -/
theorem below_235 (disc : BoundedCounts) (hscore : bound ≤ A.score)
    (h : C.StraightBounds) (hR : C.classes.R < 460)
    (hsmall : C.classes.s < 1.118)
    (harea : 2*Real.sqrt 3*C.classes.r^2*C.classes.J +
      (1+C.classes.collarGain)*C.classes.Q ≤ 1) :
    235 ≤ C.classes.R → C.classes.s < 1 := by
  intro hR'
  have hn (hr : 20 ≤ C.classes.r) :
      SiteCap C.classes.r (5+0.91562*(2*Real.sqrt 3*C.classes.r^2)) := by
    by_cases hr' : C.classes.r < 75
    · exact SiteCap.packing_20 hr hr'
    refine (C.classes.outer_middle_rate disc (le_of_not_gt hr') h.upper).mono le_rfl ?_
    linarith [show 0 ≤ 2*Real.sqrt 3*C.classes.r^2 by positivity]
  exact h.from235 hR' (C.classes.radius_20 hscore hsmall hR' hR.le
    (C.s_lower h.minimum) (C.classes.outer_site_cap disc C.radius_lower h.upper) hn harea).le

theorem middle_upper (disc : BoundedCounts) (hscore : bound ≤ A.score)
    (h : C.StraightBounds) (hsmall : C.classes.s < 1)
    (hR' : C.classes.R < 460)
    (harea : 2*Real.sqrt 3*C.classes.r^2*C.classes.J +
      (1+C.classes.collarGain)*C.classes.Q ≤ 1) : C.classes.r < 14 := by
  have hn (hr : 14 ≤ C.classes.r) :
      SiteCap C.classes.r (4+0.920*(2*Real.sqrt 3*C.classes.r^2)) := by
    by_cases hr' : C.classes.r < 75
    · exact SiteCap.packing_14 hr hr'
    refine (C.classes.outer_middle_rate disc (le_of_not_gt hr') h.upper).mono le_rfl ?_
    linarith [show 0 ≤ 2*Real.sqrt 3*C.classes.r^2 by positivity]
  have hp : 2*Real.sqrt 3*(C.classes.R+0.69)^2*C.classes.K ≤ 1 := by
    apply A.large_packing C.classes.hR (by norm_num)
    exact fun _ _ => A.clearance_690 C.radius_lower (C.s_lower h.minimum)
  exact C.classes.radius_14 hscore hsmall C.radius_lower hR'.le hp
    (C.classes.outer_site_cap disc C.radius_lower h.upper) hn harea

end Candidate
end
end GlobalOptimality
