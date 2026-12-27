import GlobalOptimality.BoundedDiscrepancy
import GlobalOptimality.StraightRows
import GlobalOptimality.NearMisses
import GlobalOptimality.FinalPacking

/-! # Candidate ranges after the row arguments -/

namespace GlobalOptimality
namespace Candidate

variable {A : Arrangement} (C : Candidate A)

theorem r_lower (hr : 17/2 ≤ C.classes.r^2) : 2.915 ≤ C.classes.r := by
  nlinarith [C.classes.hs']

theorem s_lower (hs : 1/Real.sqrt 2 ≤ C.classes.s) : ∀ i, 0.707 ≤ A.radius i := by
  have h : 0.707 ≤ 1/Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  exact (h.trans hs).trans (C.classes.radius_min ⟨i,0,0⟩)

/-- All the horizontal row tests can be used before the remaining
weighted estimates. -/
structure StraightBounds {A : Arrangement} (C : Candidate A) : Prop where
  minimum : 1/Real.sqrt 2 ≤ C.classes.s
  upper : C.classes.R < 900
  middle : 17/2 ≤ C.classes.r^2
  start : C.classes.s < 1.578
  from95 : 95 ≤ C.classes.R → C.classes.s < 1.408
  from135 : 135 ≤ C.classes.R → C.classes.s < 1.25
  from190 : 190 ≤ C.classes.R → 25/2 ≤ C.classes.r^2 → C.classes.s < 1.118
  from235 : 235 ≤ C.classes.R → C.classes.r ≤ 20 → C.classes.s < 1
  from460 : 460 ≤ C.classes.R → C.classes.s < 1
  beyond460 : 460 ≤ C.classes.R → 25 < C.classes.r

theorem straight (hs : 1/Real.sqrt 2 ≤ C.classes.s) (hr : 17/2 ≤ C.classes.r^2) :
    C.StraightBounds := by
  have hR : C.classes.R < 900 := lt_of_not_ge fun h => (C.two_sites_of_large h).not_ge hs
  have hm := C.r_lower hr
  refine ⟨hs,hR,hr,C.straight_small_75 C.radius_lower hm,
    fun h => C.straight_small_95 h hm, fun h => C.straight_small_135 h hm,
    ?_, C.straight_small_235, C.straight_small_460, ?_⟩
  · intro h hq
    exact C.straight_small_190 h (by change 3.535 ≤ C.classes.r; nlinarith [C.classes.hs'])
  · intro h
    by_contra! hr'
    exact (C.straight_small_of_large h hr').not_ge (C.s_lower hs C.smallest)

end Candidate

namespace MovingArc

theorem short_cover {R : ℝ} (hR : 75 ≤ R) (hR' : R < 250) :
    ∃ b : Band, (b.A:ℝ) ≤ R ∧ R ≤ b.upper ∧ (b.A:ℝ) < 250 := by
  by_cases h₁ : R ≤ 85
  · exact ⟨.r75, by norm_num [Band.A, Band.upper]; exact ⟨hR,h₁⟩⟩
  by_cases h₂ : R ≤ 110
  · exact ⟨.r85, by norm_num [Band.A, Band.upper]; exact ⟨le_of_not_ge h₁,h₂⟩⟩
  by_cases h₃ : R ≤ 150
  · exact ⟨.r110, by norm_num [Band.A, Band.upper]; exact ⟨le_of_not_ge h₂,h₃⟩⟩
  by_cases h₄ : R ≤ 200
  · exact ⟨.r150, by norm_num [Band.A, Band.upper]; exact ⟨le_of_not_ge h₃,h₄⟩⟩
  exact ⟨.r200, by norm_num [Band.A, Band.upper]; exact ⟨le_of_not_ge h₄,hR'.le⟩⟩

end MovingArc

namespace Classes
variable {A : Arrangement} (C : Classes A)

theorem exclude_short_critical (disc : BoundedCounts) (hscore : bound ≤ A.score)
    (hR : 75 ≤ C.R) (hR' : C.R < 250)
    (hs : C.s < 1/Real.sqrt 2) (hr : C.r^2 ≤ 581/64)
    (hnear : ∀ b : MovingArc.Band, (b.A:ℝ) ≤ C.R → C.R ≤ b.upper →
      ∀ a, a.1 ∈ C.large → 2*Real.pi*C.R*b.h ≤ (C.nearMisses.sites a).card) :
    False := by
  obtain ⟨b,hb,hU,hb'⟩ := MovingArc.short_cover hR hR'
  exact C.critical_near hscore hs hr (disc.arc hR (by linarith)) b hb' hU C.nearMisses
    (hnear b hb hU)

end Classes
end GlobalOptimality
