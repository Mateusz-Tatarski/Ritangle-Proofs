import GlobalOptimality.CoarseExclusions
import GlobalOptimality.LargeRows
import GlobalOptimality.MiddleCount
import GlobalOptimality.FourierDiscrepancy
import GlobalOptimality.Discrepancy

/-! # Radius cases after the two-site and large-radius tests

The middle radius is bounded without any lattice discrepancy input in
the range R ≥ 900. For the smaller range the two-radius packing
inequality treats the case in which the radii are comparable.
-/

namespace GlobalOptimality

theorem SiteCap.middle_rate {r : ℝ} (hr : 100 ≤ r^2) :
    SiteCap r (2 + 0.931*(2*Real.sqrt 3*r^2)) := by
  intro c
  linarith [MeshCount.middle_rate (c := c) hr]

theorem SiteCap.critical {r : ℝ} (hr : r^2 ≤ 581/64) : SiteCap r 32 := by
  intro c
  exact_mod_cast MeshCount.card_le_32_critical (c := c) hr

theorem SiteCap.coarse {R : ℝ} (hR : 75 ≤ R) :
    SiteCap R (Real.pi*R^2 + 0.2146*Real.pi*R) → SiteCap R (1.004*(Real.pi*R^2)) := by
  intro h
  apply h.mono le_rfl
  have hR' : 0 ≤ R := by linarith
  have hp : 0 ≤ Real.pi*R := by positivity
  linarith only [hp, mul_le_mul_of_nonneg_right hR hp]

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

theorem two_sites_of_large (hR : 900 ≤ C.classes.R) : C.classes.s < 1/Real.sqrt 2 := by
  refine (C.small_lt_of_large hR).trans ?_
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- The unbounded range has a bounded middle radius, even without a
translated-disc discrepancy estimate. -/
theorem small_middle_of_large (hscore : bound ≤ A.score) (hR : 900 ≤ C.classes.R) :
    C.classes.r < 72 := by
  by_contra! hr
  exact C.classes.exclude_very_large hscore (C.two_sites_of_large hR) hr hR

theorem middle_lt_ten_of_large (hscore : bound ≤ A.score) (hR : 900 ≤ C.classes.R)
    (hcap : SiteCap C.classes.R (Real.pi*C.classes.R^2 + 0.2146*Real.pi*C.classes.R)) :
    C.classes.r^2 < 100 := by
  by_contra! hr
  exact C.classes.exclude_large_of_discrepancy hscore (C.two_sites_of_large hR)
    hR (SiteCap.middle_rate hr) hcap

/-- On the entire unbounded interval, the row obstruction and the
Fourier estimate jointly force the two-site, bounded-middle case. -/
theorem large_radius_case (hscore : bound ≤ A.score) (hR : 900 ≤ C.classes.R) :
    C.classes.s < 0.707 ∧ 17/2 ≤ C.classes.r^2 ∧ C.classes.r^2 < 100 :=
  ⟨C.small_lt_of_large hR, C.middle_lower (by change 215 ≤ C.classes.R; linarith),
    C.middle_lt_ten_of_large hscore hR (DiscFourier.discrepancy hR)⟩

theorem small_case (hscore : bound ≤ A.score) (hs : C.classes.s < 1/Real.sqrt 2)
    (hcap : SiteCap C.classes.R (Real.pi*C.classes.R^2 + 0.2146*Real.pi*C.classes.R)) :
    17/2 ≤ C.classes.r^2 ∧
      (C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) := by
  have hR : 75 ≤ C.classes.R := C.radius_lower
  refine ⟨C.classes.middle_of_discrepancy hscore hR hcap, ?_⟩
  by_cases hr : C.classes.r^2 < 100
  · exact Or.inl hr
  refine Or.inr ⟨?_, ?_⟩
  · by_contra! h
    exact hr (C.middle_lt_ten_of_large hscore h hcap)
  · by_contra! h
    exact C.classes.exclude_comparable hscore hs h
      (SiteCap.middle_rate (le_of_not_gt hr)) (SiteCap.coarse hR hcap)

end Candidate

/-- A single upper bound covering both estimates of Section 6. -/
def TranslatedDiscBound : Prop :=
  ∀ R : ℝ, 75 ≤ R → SiteCap R (Real.pi*R^2 + 0.2146*Real.pi*R)

def BoundedDiscBound : Prop :=
  ∀ R : ℝ, 75.1 < R → R < 900 → SiteCap R (Real.pi*R^2 + 0.2146*Real.pi*R)

theorem TranslatedDiscBound.of_bounded (h : BoundedDiscBound) : TranslatedDiscBound := by
  intro R hR
  by_cases hlarge : 900 ≤ R
  · exact DiscFourier.discrepancy hlarge
  by_cases hsmall : R ≤ 75.1
  · refine (MeshCount.discrepancy_start hR hsmall).mono le_rfl ?_
    have hp : 0 ≤ R := by linarith
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg R),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp, hp]
  exact h R (lt_of_not_ge hsmall) (lt_of_not_ge hlarge)

/-- Remaining cases with two-site repairs and with at least four available
sites per small disc. The numerical tests of Section 7.2 are built into
the ranges in the first field. -/
structure RemainingCases : Prop where
  two : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    C.classes.s < 1/Real.sqrt 2 → 17/2 ≤ C.classes.r^2 →
    (C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) → False
  four : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    1/Real.sqrt 2 ≤ C.classes.s → C.classes.R < 900 → 17/2 ≤ C.classes.r^2 →
    200 ≤ C.classes.R ∧ C.classes.R < 345 ∧
    25/2 ≤ C.classes.r^2 ∧ C.classes.r^2 < 196 ∧ C.classes.s < 1

theorem RadiusReductions.of_cases
    (pre : ∀ (A : Arrangement), bound ≤ A.score → ∀ i,
      (∀ j, A.radius j ≤ A.radius i) → 10 < A.radius i →
      (∃ j, A.radius j < 3.8) → 75 ≤ A.radius i)
    (disc : TranslatedDiscBound) (cases : RemainingCases) : RadiusReductions where
  preliminary := pre
  finalRange := by
    intro A hs C
    have hN := disc C.classes.R C.radius_lower
    by_cases hsmall : C.classes.s < 1/Real.sqrt 2
    · obtain ⟨h₁, h₂⟩ := C.small_case hs hsmall hN
      exact (cases.two A hs C hsmall h₁ h₂).elim
    have hR : C.classes.R < 900 := lt_of_not_ge fun h => hsmall (C.two_sites_of_large h)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cases.four A hs C (le_of_not_gt hsmall) hR
      (C.classes.middle_of_discrepancy hs C.radius_lower hN)
    exact ⟨h₁, h₂, h₃, h₄, le_of_not_gt hsmall, h₅⟩

/-- The remaining inputs consist of the initial radius test, a
bounded translated-disc count, the two residual cases, and the final
face estimates. -/
theorem global_optimality_of_cases
    (pre : ∀ (A : Arrangement), bound ≤ A.score → ∀ i,
      (∀ j, A.radius j ≤ A.radius i) → 10 < A.radius i →
      (∃ j, A.radius j < 3.8) → 75 ≤ A.radius i)
    (disc : BoundedDiscBound) (cases : RemainingCases) (estimates : FinalEstimates) :
    GlobalClaim :=
  global_optimality_of_estimates
    (RadiusReductions.of_cases pre (TranslatedDiscBound.of_bounded disc) cases) estimates

end GlobalOptimality
