import GlobalOptimality.PricePayments
import GlobalOptimality.RadiusPricing

/-! # The eight regions left by the strip, ratio and chord estimates -/
namespace GlobalOptimality.Prices
open Real
noncomputable section
set_option maxHeartbeats 1300000

/-- The entries are the small-disc capacity, a lower radius in thousandths,
and a strict upper bound on the large radius. The last two numbers give
the interval of squared middle radii in units of 1/262144. -/
structure Tables : Prop where
  fourLow : Complete ⟨4,707,460⟩ 2490368 3276800
  fourHigh : Complete ⟨4,707,460⟩ 34668544 51380224
  four : Complete ⟨4,707,345⟩ 3276800 51380224
  five : Complete ⟨5,1000,235⟩ 2490368 235929600
  sixLow : Complete ⟨6,1118,235⟩ 2490368 3276800
  six : Complete ⟨6,1118,190⟩ 3276800 150994944
  seven : Complete ⟨7,1250,135⟩ 2490368 75759616
  nine : Complete ⟨9,1408,95⟩ 2490368 37748736

variable {A : Arrangement} {C : Candidate A}

private theorem four_setup {U : ℕ} (hrow : C.StraightBounds)
    (h8 : 8*C.classes.r ≤ C.classes.R) (hs : C.classes.s < 1) (hu : C.classes.R < U) :
    Setup C ⟨4,707,U⟩ := by
  have hb : 0.707 ≤ C.classes.s := C.s_lower hrow.minimum C.smallest
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,fun _ => hs,h8,hu,hrow.upper⟩
  · norm_num; linarith
  simpa using SiteCap.small hs

/-- The area comparison gives the small and middle bands of Proposition
10.1. The same table for four sites reaches the lower endpoint of
Proposition 12.1, so we record the stronger lower bound already here. -/
structure AreaRange (C : Candidate A) : Prop where
  lower : 200 < C.classes.R
  upper : C.classes.R < 460
  small : C.classes.s < 1
  near : 25/2 ≤ C.classes.r^2
  far : C.classes.r < 14

theorem Tables.areas (H : Tables) (disc : BoundedCounts) (collar : Collar.TwoLargeCheck)
    (hs : bound ≤ A.score) (hrow : C.StraightBounds) (h8 : 8*C.classes.r ≤ C.classes.R) :
    AreaRange C := by
  have ha := C.collar collar h8
  have hR := C.upper_460 disc hs hrow ha
  have hr := C.sector_exclusion disc hs hrow hR (C.sector_count hrow)
  have hpos := C.classes.hs
  have hrpos := C.classes.hs'
  have hl : (2490368:ℝ) ≤ 262144*C.classes.r^2 := by linarith only [hr]
  by_cases h₁ : C.classes.s < 1
  · have hf := four_setup (U := 460) hrow h8 h₁ (by exact_mod_cast hR)
    have hm := C.middle_upper disc hs hrow h₁ hR ha
    have hq : 25/2 ≤ C.classes.r^2 := by
      by_contra! h
      exact H.fourLow.exclude disc hf hs (by exact_mod_cast hl) (by norm_num;linarith)
    refine ⟨?_,hR,h₁,hq,hm⟩
    by_contra! h
    exact H.four.exclude disc (four_setup hrow h8 h₁ (by norm_num; linarith)) hs
      (by norm_num;linarith) (by norm_num;nlinarith)
  exfalso
  by_cases h₂ : C.classes.s < 1.118
  · have hu : C.classes.R < 235 := lt_of_not_ge fun h => h₁ (C.below_235 disc hs hrow hR h₂ ha h)
    have hc : SiteCap C.classes.s 5 := fun _ => by exact_mod_cast MeshCount.card_le_5 (by nlinarith)
    have he : Setup C ⟨5,1000,235⟩ := by
      refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,by norm_num,h8,?_,hrow.upper⟩
      · norm_num; linarith
      · simpa using hc
      norm_num; exact hu
    exact H.five.exclude disc he hs (by exact_mod_cast hl) (by norm_num;nlinarith)
  by_cases h₃ : C.classes.s < 1.25
  · have hc : SiteCap C.classes.s 6 := fun _ => by exact_mod_cast MeshCount.card_le_6 (by nlinarith)
    have he {U : ℕ} (hu : C.classes.R < U) : Setup C ⟨6,1118,U⟩ := by
      refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,by norm_num,h8,hu,hrow.upper⟩
      · norm_num; linarith
      simpa using hc
    by_cases hq : C.classes.r^2 < 25/2
    · have hu : C.classes.R < 235 := lt_of_not_ge fun h => h₁ (hrow.from235 h (by nlinarith))
      exact H.sixLow.exclude disc (he (by norm_num;exact hu)) hs
        (by exact_mod_cast hl) (by norm_num;linarith)
    have hu : C.classes.R < 190 := lt_of_not_ge fun h => h₂ (hrow.from190 h (le_of_not_gt hq))
    exact H.six.exclude disc (he (by norm_num;exact hu)) hs (by norm_num;linarith) (by norm_num;nlinarith)
  by_cases h₄ : C.classes.s < 1.408
  · have hu : C.classes.R < 135 := lt_of_not_ge fun h => h₃ (hrow.from135 h)
    have hc : SiteCap C.classes.s 7 := fun _ => by exact_mod_cast MeshCount.card_le_7 (by nlinarith)
    have he : Setup C ⟨7,1250,135⟩ := by
      refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,by norm_num,h8,?_,hrow.upper⟩
      · norm_num; linarith
      · simpa using hc
      norm_num; exact hu
    exact H.seven.exclude disc he hs (by exact_mod_cast hl) (by norm_num;nlinarith)
  have hu : C.classes.R < 95 := lt_of_not_ge fun h => h₄ (hrow.from95 h)
  have hc : SiteCap C.classes.s 9 := fun _ => by exact_mod_cast MeshCount.card_le_9 (by nlinarith [hrow.start])
  have he : Setup C ⟨9,1408,95⟩ := by
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,by norm_num,h8,?_,hrow.upper⟩
    · norm_num; linarith
    · simpa using hc
    norm_num; exact hu
  exact H.nine.exclude disc he hs (by exact_mod_cast hl) (by norm_num;nlinarith)

/-- Four chords force the strict upper endpoint of Proposition 12.1.
The longer middle radii use the last four-site area interval instead. -/
theorem Tables.chord (H : Tables) (disc : BoundedCounts) (chords : FourIndices.FourChordChecks)
    (hs : bound ≤ A.score) (hrow : C.StraightBounds) (h8 : 8*C.classes.r ≤ C.classes.R)
    (h : AreaRange C) : C.classes.R < 345 := by
  have hrpos := C.classes.hs'
  have hq := h.near
  by_cases hlim : C.classes.r ≤ 11.5
  · exact C.radius_lt_345_of_chordChecks chords h.upper.le (by change 3.535 ≤ C.classes.r; nlinarith)
      hlim hrow.minimum h.small.le
  have hf := four_setup (U := 460) hrow h8 h.small (by exact_mod_cast h.upper)
  exact (H.fourHigh.exclude disc hf hs (by norm_num;nlinarith) (by norm_num;nlinarith [h.far])).elim

/-- Close the final rectangle using the same table as at the lower endpoint. -/
theorem Tables.exclude (H : Tables) (disc : BoundedCounts) (collar : Collar.TwoLargeCheck)
    (chords : FourIndices.FourChordChecks)
    (hs : bound ≤ A.score) (hrow : C.StraightBounds) (h8 : 8*C.classes.r ≤ C.classes.R) : False := by
  have h := H.areas disc collar hs hrow h8
  have hR := H.chord disc chords hs hrow h8 h
  have hrpos := C.classes.hs'
  exact H.four.exclude disc (four_setup hrow h8 h.small (by norm_num;exact hR)) hs
    (by norm_num; linarith [h.near]) (by norm_num; nlinarith [h.far])

end
end GlobalOptimality.Prices
