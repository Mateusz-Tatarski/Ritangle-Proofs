import GlobalOptimality.PriceData
import GlobalOptimality.InitialVerified
import GlobalOptimality.ChordVerified
import GlobalOptimality.FlorianVerified
import GlobalOptimality.RatioCertificates
import GlobalOptimality.CollarBound
import GlobalOptimality.DirectBound
import GlobalOptimality.CriticalConsequences
import GlobalOptimality.DirectRepairs
import GlobalOptimality.MarkedVerified
import GlobalOptimality.CollarRatio

/-! # The global comparison

All circle packing, site count and interval estimates used below are
proved in the imported modules. The lower construction supplies the
opposite inequality and a sequence of scores tending to the bound.
-/

namespace GlobalOptimality

theorem Candidate.exclude_two {A : Arrangement} (C : Candidate A)
    (hs : bound ≤ A.score) (hsmall : C.classes.s < 1/Real.sqrt 2)
    (hN : SiteCap C.classes.R (Real.pi*C.classes.R^2 + 0.2146*Real.pi*C.classes.R)) :
    False := by
  obtain ⟨hr,hr'⟩ := C.small_case hs hsmall hN
  by_cases hcrit : C.classes.r^2 ≤ 581/64
  · exact Critical.exclude_critical C.classes hs C.radius_lower hsmall hr hcrit
  exact C.remaining_two packedBoundedCounts Florian.verified_eighth Cells.marked.weighted
    hs hsmall (lt_of_not_ge hcrit) hr' hN

theorem Candidate.reduced {A : Arrangement} (C : Candidate A) (hs : bound ≤ A.score) :
    C.StraightBounds := by
  have hN := (TranslatedDiscBound.of_bounded packedBoundedCounts.coarse) C.classes.R C.radius_lower
  by_cases hsmall : C.classes.s < 1/Real.sqrt 2
  · exact (C.exclude_two hs hsmall hN).elim
  have hr := C.classes.middle_of_discrepancy hs C.radius_lower hN
  exact C.straight (le_of_not_gt hsmall) hr

/-- Proposition 6.2. This step precedes the exclusion of small discs
that cover at most two sites. -/
theorem Arrangement.three_radii (A : Arrangement) (hs : bound ≤ A.score) :
    ∃ C : Candidate A, 75 < C.classes.R ∧ 17/2 ≤ C.classes.r^2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ A.radius
    ⟨⟨0, A.orbitCount_pos⟩, Finset.mem_univ _⟩
  have hmax := fun j => hi j (Finset.mem_univ _)
  have hR := Initial.largest_gt_75 (A := A) (by linarith [bound_gt]) i hmax
  obtain ⟨C⟩ := A.candidate hs i hmax hR.le
  have hN := (TranslatedDiscBound.of_bounded packedBoundedCounts.coarse) C.classes.R C.radius_lower
  exact ⟨C,hR.trans_le (C.maximum i),C.classes.middle_of_discrepancy hs C.radius_lower hN⟩

/-- The radius reduction of Sections 4–7. The candidate records three
distinct, attained radii. The straight-row bounds include the upper
limit 900, the lower bound on the small radius, and the middle cutoff. -/
theorem Arrangement.radius_reduction (A : Arrangement) (hs : bound ≤ A.score) :
    ∃ C : Candidate A, 75 < C.classes.R ∧ C.StraightBounds := by
  obtain ⟨C,hR,_⟩ := A.three_radii hs
  exact ⟨C,hR,C.reduced hs⟩

/-- The strict upper bound, sharpness and nonattainment for real-period
coverings with at most three positive radii. -/
theorem global_optimality : GlobalClaim := by
  apply globalClaim_iff.mpr
  intro A
  by_contra! hs
  obtain ⟨C,_,hrow⟩ := A.radius_reduction hs
  have h8 := C.ratio packedBoundedCounts Florian.verified_eighth MeshCount.ratioMesh hs hrow
  exact Prices.verified.exclude packedBoundedCounts Collar.two_large
    FourIndices.Arc.verified hs hrow h8.le

/-- Theorem 1.1, with the approximation quantifier from the paper explicit. -/
theorem theorem_1_1 :
    (∀ A : Arrangement, A.score < bound) ∧
    (∀ p : ℝ, p < bound → ∃ A : Arrangement, p < A.score) ∧
    IsLUB allScores bound ∧ Pstar = bound ∧ bound ∉ allScores :=
  ⟨global_optimality.1, fun _ hp => exists_score_gt hp, global_optimality.2⟩

theorem Arrangement.score_lt_bound (A : Arrangement) : A.score < bound :=
  global_optimality.1 A

theorem Pstar_eq : Pstar = 30 / (1 - Real.pi / (2 * Real.sqrt 3)) :=
  global_optimality.2.2.1

theorem Arrangement.exists_better (A : Arrangement) :
    ∃ B : Arrangement, A.score < B.score :=
  exists_score_gt A.score_lt_bound

end GlobalOptimality
