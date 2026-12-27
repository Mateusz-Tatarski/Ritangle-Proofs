module

public import GlobalOptimality.ArrangementRows

@[expose] public section

namespace GlobalOptimality

/-- Exact data for the one-run exterior-row test. The third-disc argument
delivers the nearby-owner cap; the remaining row comparisons are rational. -/
structure OuterRowWitness where
  radiusFloor : ℚ
  minimumOwner : ℚ
  ownerCap : ℚ
  gapCap : ℚ
  heightCap : ℚ
  midpointCap : ℚ
  errorCap : ℚ
  steps : ℕ

def OuterRowWitness.check (w : OuterRowWitness) : Bool :=
  decide (0 < w.radiusFloor ∧
    w.gapCap+((w.steps:ℚ)+1)^2/(8*w.radiusFloor) ≤ w.heightCap ∧
    w.heightCap ≤ w.minimumOwner ∧
    0 ≤ w.midpointCap ∧ w.gapCap+1/(8*w.radiusFloor) ≤ w.midpointCap ∧
    0 ≤ w.errorCap ∧
    (1+w.minimumOwner/w.radiusFloor)*w.heightCap*(2*w.minimumOwner-w.heightCap)
      ≤ w.errorCap^2 ∧
    1+w.minimumOwner/w.radiusFloor+w.errorCap+w.errorCap < 2*w.minimumOwner ∧
    (2*w.ownerCap < (w.steps:ℚ) ∨ w.midpointCap < w.ownerCap ∧
      w.midpointCap*(2*w.ownerCap-w.midpointCap) < (w.steps:ℚ)^2/4))

theorem OuterRowWitness.check_sound (w : OuterRowWitness) (h : w.check = true)
    (A : Arrangement) (central : DiscAddress A)
    (hr : (w.radiusFloor:ℝ) ≤ central.size)
    (hb : ∀ d : DiscAddress A, (w.minimumOwner:ℝ) ≤ d.size)
    (hg : ((⌊central.position.im + central.size⌋ + 1 : ℤ) : ℝ) -
      central.position.im - central.size ≤ (w.gapCap:ℝ))
    (howner : ∀ z : ℂ, ∀ d : DiscAddress A, d ≠ central →
      central.size < ‖z-central.position‖ →
      ‖z-central.position‖-central.size ≤ (w.heightCap:ℝ) →
      dist z d.position ≤ d.size → d.size ≤ (w.ownerCap:ℝ)) : False := by
  unfold check at h
  obtain ⟨hr₀,hH,hHb,hm,hmD,hE,hEsq,hcut,hend⟩ := of_decide_eq_true h
  apply A.outer_row_excludes central w.steps (r₀ := (w.radiusFloor:ℝ))
    (b := (w.minimumOwner:ℝ)) (t := (w.ownerCap:ℝ)) (D := (w.gapCap:ℝ))
    (H := (w.heightCap:ℝ)) (m := (w.midpointCap:ℝ)) (E := (w.errorCap:ℝ))
    _ hr hb hg _ _ _ _ _ _ _ _ howner
  · exact_mod_cast hr₀
  · exact_mod_cast hH
  · exact_mod_cast hHb
  · exact_mod_cast hm
  · exact_mod_cast hmD
  · exact_mod_cast hE
  · exact_mod_cast hEsq
  · exact_mod_cast hcut
  · rcases hend with hend | ⟨hmt,hcut⟩
    · left
      exact_mod_cast hend
    · right
      refine ⟨by exact_mod_cast hmt, ?_⟩
      have hh := Rat.cast_lt (K := ℝ).mpr hcut
      push_cast at hh
      exact hh

end GlobalOptimality

end
