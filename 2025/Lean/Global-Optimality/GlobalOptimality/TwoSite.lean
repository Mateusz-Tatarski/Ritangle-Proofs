import GlobalOptimality.Pricing
import GlobalOptimality.ProofChain

/-! # Two-site repairs outside the critical interval

Charging a nonlarge orbit at rate (g n - 2)/p is the general
weighted estimate with allowance 2/g and rate p/g. This includes
the unused allowance of a small disc in the same budget.
-/

namespace GlobalOptimality
open FinalDensity
noncomputable section

namespace Classes
variable {A : Arrangement} (C : Classes A)

/-- The strict inequality follows even if the perimeter term vanishes,
because the coefficient of 1-Q exceeds 1/15. -/
theorem repair_contradiction {g p c e : ℝ} (hs : bound ≤ A.score)
    (hg : 0 < g) (hp : 0 < p)
    (hα : g-p = 1/15+0.000006)
    (hgain : e*g ≤ p*c*C.r)
    (hc : SiteCap C.R (Real.pi*C.R^2+2*e*Real.pi*C.R))
    (havg : A.excessBound C.R (excessAllowance A C.R C.r c (p/g) 0 0) (2/g)) :
    False := by
  have hD := C.density_bound hs
  have hQ := C.packing
  have hP := C.perimeter_nonneg
  have hK := C.nonneg.2.2
  have hR := C.hR
  have hcnt := A.site_count_of_average C.R _ _ (2/g) hc havg
  have hcount : g*(1-C.Q-e*C.perimeter) ≤
      2*(C.S+C.J+C.K) + p*(1-C.Q-c*C.r*C.perimeter) := by
    rw [one_div,← A.discDensity_eq,← C.total] at hcnt
    unfold excessAllowance at hcnt
    have he : 2*c*C.r/C.R*C.Q = c*C.r*C.perimeter := by
      unfold Q perimeter
      field_simp
    have h₁ := mul_le_mul_of_nonneg_left hcnt hg.le
    rw [mul_add,mul_add,show g*(2/g*(C.S+C.J+C.K-A.largeDensity C.R)) =
        2*(C.S+C.J+C.K-A.largeDensity C.R) by field_simp,
      show g*(p/g*(1-(1+2*c*C.r/C.R)*(Real.pi*C.R^2*A.largeDensity C.R)-0*0)) =
        p*(1-(1+2*c*C.r/C.R)*C.Q) by unfold Q K; field_simp; ring] at h₁
    rw [add_mul (1:ℝ) (2*c*C.r/C.R),one_mul,he] at h₁
    unfold Q perimeter K at *
    linarith only [h₁,hK]
  have h₁ := mul_le_mul_of_nonneg_right hgain hP
  have h₂ := mul_le_mul_of_nonneg_right hα.ge (show 0 ≤ 1-C.Q by linarith [delta_bounds.2])
  have h₃ : 0 < 1-C.Q := by linarith [delta_bounds.2]
  linarith only [hD,hQ,hcount,h₁,h₂,h₃]

end Classes

namespace Repairs

variable {A : Arrangement} {C : Candidate A}

/-- Local inequalities from the mixed-face and interior comparisons.
The allowance on a small disc includes any reduction of its repair cost. -/
structure Plan (C : Candidate A) (e : ℝ) (F S : Type) [Fintype F] [Fintype S] where
  g : ℝ
  p : ℝ
  c : ℝ
  hg : 0 < g
  hp : 0 < p
  gap : g-p = 1/15+0.000006
  gain : e*g ≤ p*c*C.classes.r
  I : Incidences A F
  L : Allocation A F I S
  weight : Fin A.orbitCount → Period → ℝ
  bounded : ∀ i, ∃ M, ∀ z, |weight i z| ≤ M
  local_bound : ∀ f z, I.payment weight f z ≤ I.area f
  site : ∀ i z, if A.radius i = C.classes.R then
      largeCost C.classes.R C.classes.r c ≤ weight i z - L.credit i z
    else ((A.assignedSites i z).card-2/g)/(p/g) ≤ weight i z - L.credit i z
  edge : 0 ≤ ∑ j, I.edgeCost j

theorem Plan.exclude {F S : Type} [Fintype F] [Fintype S] {e : ℝ} (L : Plan C e F S)
    (hs : bound ≤ A.score) (hc : SiteCap C.classes.R (Real.pi*C.classes.R^2+2*e*Real.pi*C.classes.R)) :
    False :=
  C.classes.repair_contradiction hs L.hg L.hp L.gap L.gain hc
    (weighted_excess L.I L.L C.classes.R C.classes.r L.c (L.p/L.g) 0 0 (2/L.g)
      (div_pos L.hp L.hg) L.weight L.bounded L.local_bound L.site (by simpa using L.edge))

/-- The two large-radius regimes require different translated-disc
bounds. The local estimates use no hypothesis about the score. -/
def FaceTests : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), C.classes.s < 1/Real.sqrt 2 →
    581/64 < C.classes.r^2 →
    (C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) →
    ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S),
      Nonempty (Plan C (if C.classes.R < 900 then 0.086 else 0.1073) F S)

theorem FaceTests.exclude (h : FaceTests) (disc : BoundedCounts)
    (C : Candidate A) (hs : bound ≤ A.score) (hsmall : C.classes.s < 1/Real.sqrt 2)
    (hr : 581/64 < C.classes.r^2)
    (hr' : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) :
    False := by
  obtain ⟨F,S,iF,iS,⟨L⟩⟩ := h A C hsmall hr hr'
  apply L.exclude hs
  split
  · next hR => exact disc.arc C.radius_lower hR
  · next hR =>
    apply (DiscFourier.discrepancy (le_of_not_gt hR)).mono le_rfl
    linarith

end Repairs
end
end GlobalOptimality
