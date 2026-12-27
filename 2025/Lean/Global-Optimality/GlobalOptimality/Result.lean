import GlobalOptimality.ThreeSizes
import GlobalOptimality.UniformBound
import GlobalOptimality.FinalGeometry

/-! # Assembly of the sharp bound

A competitor is a covering whose score is at least the proposed supremum.
The proved reductions first exclude maximum radius at most ten and then
force three radii for maximum radius at least 75. This file also gives a sufficient
criterion via the paper's final rectangle. The proof in `Main` uses a
single family of comparisons covering that rectangle and the earlier
ranges together.
-/

namespace GlobalOptimality
open Finset

/-- The full target of Theorem 1.1, including strictness at equality. -/
def GlobalClaim : Prop :=
  (∀ A : Arrangement, A.score < bound) ∧ IsLUB allScores bound ∧
  Pstar = bound ∧ bound ∉ allScores

theorem globalClaim_iff : GlobalClaim ↔ ∀ A : Arrangement, A.score < bound := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  have hlub := isLUB_of_strict_upper h
  refine ⟨h, hlub, hlub.sSup_eq, ?_⟩
  rintro ⟨A, he⟩
  exact (h A).ne he

/-- Data obtained from the six-site argument and the packing inequalities. -/
structure Candidate (A : Arrangement) where
  largest : Fin A.orbitCount
  middle : Fin A.orbitCount
  smallest : Fin A.orbitCount
  maximum : ∀ i, A.radius i ≤ A.radius largest
  small : A.radius smallest < 1.7
  first : A.radius smallest < A.radius middle
  second : A.radius middle < A.radius largest
  sizes : ∀ i, A.radius i = A.radius smallest ∨ A.radius i = A.radius middle ∨
    A.radius i = A.radius largest
  radius_lower : 75 ≤ A.radius largest
  middle_lower : 215 ≤ A.radius largest → 17/2 ≤ A.radius middle ^ 2

theorem Arrangement.candidate (A : Arrangement) (hs : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 75 ≤ A.radius i) : Nonempty (Candidate A) := by
  classical
  obtain ⟨j, k, hj, hjk, hki⟩ := A.three_sizes hs i hmax hR
  have hclasses (l : Fin A.orbitCount) : A.radius l = A.radius j ∨
      A.radius l = A.radius k ∨ A.radius l = A.radius i := by
    by_contra! h
    have hsub : ({A.radius l, A.radius j, A.radius k, A.radius i} : Finset ℝ) ⊆ A.sizes := by
      simp [insert_subset_iff, A.radius_mem]
    have hc := card_le_card hsub
    simp [h.1, h.2.1, h.2.2, hjk.ne, hki.ne, (hjk.trans hki).ne] at hc
    have := A.sizes_card
    omega
  refine ⟨⟨i, k, j, hmax, hj, hjk, hki, hclasses, hR, ?_⟩⟩
  intro h215
  obtain ⟨l, hl, hli⟩ := A.exists_middle_radius hs i hmax h215
  rcases hclasses l with he | he | he
  · rw [he] at hl
    nlinarith [A.radius_pos j]
  · rwa [he] at hl
  · exact (hli.ne he).elim

/-- Remaining radius restrictions from Sections 4 and 6–12.
The first field handles the portion of the initial radius range left
after the radius-ten count. The second field uses the actual three
radii of the candidate. -/
structure RadiusReductions : Prop where
  preliminary : ∀ (A : Arrangement), bound ≤ A.score → ∀ i,
    (∀ j, A.radius j ≤ A.radius i) → 10 < A.radius i →
    (∃ j, A.radius j < 3.8) → 75 ≤ A.radius i
  finalRange : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    200 ≤ A.radius C.largest ∧ A.radius C.largest < 345 ∧
    25/2 ≤ A.radius C.middle ^ 2 ∧ A.radius C.middle ^ 2 < 196 ∧
    1/Real.sqrt 2 ≤ A.radius C.smallest ∧ A.radius C.smallest < 1

/-- Sufficient local estimates for the separate final-rectangle argument. -/
def FinalEstimates : Prop :=
  ∀ (A : Arrangement) (C : Candidate A),
    200 ≤ A.radius C.largest → A.radius C.largest < 345 →
    25/2 ≤ A.radius C.middle ^ 2 → A.radius C.middle ^ 2 < 196 →
    1/Real.sqrt 2 ≤ A.radius C.smallest → A.radius C.smallest < 1 →
    ∀ b ∈ FinalDensity.bands, b.Contains (A.radius C.largest) →
    ∀ r ∈ b.rows, r.Contains (A.radius C.middle ^ 2) →
      Nonempty (FinalDensity.FaceInputs A (A.radius C.largest) (A.radius C.middle ^ 2) b r)

/-- An alternative assembly lemma using the separate final rectangle.
See `global_optimality` in `Main` for the unconditional theorem. -/
theorem global_optimality_of_estimates (reduction : RadiusReductions)
    (estimates : FinalEstimates) : GlobalClaim := by
  apply globalClaim_iff.mpr
  intro A
  by_contra! hs
  obtain ⟨i, _, hi⟩ := exists_max_image univ A.radius
    ⟨⟨0, A.orbitCount_pos⟩, mem_univ _⟩
  have hmax := fun j => hi j (mem_univ _)
  obtain ⟨j, hj⟩ := A.exists_radius_gt_ten (by linarith [bound_gt])
  have hR := reduction.preliminary A hs i hmax (hj.trans_le (hmax j))
    (A.exists_radius_lt_38 (by linarith [bound_gt]))
  obtain ⟨C⟩ := A.candidate hs i hmax hR
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := reduction.finalRange A hs C
  have hsmall : ∀ j, 0.707 ≤ A.radius j := by
    have ht : 0.707 ≤ 1 / Real.sqrt 2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    intro j
    rcases C.sizes j with hj | hj | hj
    · exact ht.trans (h₅.trans_eq hj.symm)
    · exact ht.trans (h₅.trans (C.first.le.trans_eq hj.symm))
    · exact ht.trans (h₅.trans ((C.first.trans C.second).le.trans_eq hj.symm))
  have h := FinalDensity.exclude_arrangement A h₁ h₂ h₃ h₄ hsmall
    (estimates A C h₁ h₂ h₃ h₄ h₅ h₆)
  exact (h.trans bound_gt).not_ge hs

end GlobalOptimality
