import GlobalOptimality.CriticalSquares
import GlobalOptimality.PackedGamma
import GlobalOptimality.FourierDiscrepancy

/-! # Exterior sites in squares

The grid and the packing need not have a common period. We count the
exterior sites themselves, counting a site on several disc boundaries
only once. The limits below are valid on any common subsequence.
-/

namespace GlobalOptimality

/-- The two translated-disc estimates in Lemma 6.1, both valid at 900. -/
theorem translated_disc_bounds {R : ℝ} (h : 75 ≤ R) :
    (R ≤ 900 → SiteCap R (3.141592*R^2 + 0.54*R)) ∧
    (900 ≤ R → SiteCap R (Real.pi*R^2 + 0.1073*(2*Real.pi*R))) := by
  refine ⟨MeshCount.Packed.bounded h, fun h' => ?_⟩
  apply (DiscFourier.discrepancy h').mono le_rfl
  exact le_of_eq (by ring)

namespace Critical
open Filter Finset SquareDensity
open scoped Classical Topology
noncomputable section

variable {A : Arrangement} (C : Classes A)

def exteriorSites (t : ℝ) := (sites t).filter (exterior C)

def exteriorRatio (t : ℝ) := ((exteriorSites C t).card:ℝ) / (4*t^2)

def nearMisses (t : ℝ) := exteriorSites C t \ (reached C t ∪ farMisses C t)

def nearRatio (t : ℝ) := ((nearMisses C t).card:ℝ) / (4*t^2)

theorem in_near {z : Site} {t : ℝ} :
    z ∈ nearMisses C t ↔ z ∈ sites t ∧ exterior C z ∧ ¬middleReaches C z ∧
      ∃ d : DiscAddress A, d.size = C.R ∧ dist (grid z.1 z.2) d.position ≤ C.R+0.97 := by
  simp only [nearMisses,Finset.mem_sdiff,exteriorSites,mem_filter,mem_union,reached,farMisses]
  constructor
  · rintro ⟨⟨hz,he⟩,h⟩
    have hm : ¬middleReaches C z := fun hm => h (.inl ⟨hz,he,hm⟩)
    refine ⟨hz,he,hm,?_⟩
    by_contra! hf
    exact h (.inr ⟨hz,hm,hf⟩)
  rintro ⟨hz,he,hm,d,hd,hz'⟩
  refine ⟨⟨hz,he⟩,?_⟩
  rintro (h|h)
  · exact hm h.2.2
  exact hz'.not_gt (h.2.2 d hd)

theorem far_outside {z : Site} {t : ℝ} (hz : z ∈ farMisses C t) :
    z ∈ exteriorSites C t := by
  obtain ⟨hz,_,hf⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,fun d hd => lt_trans (by linarith) (hf d hd)⟩

theorem split_exterior (t : ℝ) :
    exteriorRatio C t = uRatio C t + nearRatio C t + farRatio C t := by
  have hd : Disjoint (reached C t) (farMisses C t) := by
    intro s hs hf z hz
    exact ((mem_filter.mp (hf hz)).2.1 ((mem_filter.mp (hs hz)).2.2)).elim
  have hsub : reached C t ∪ farMisses C t ⊆ exteriorSites C t := by
    intro z hz
    rcases mem_union.mp hz with hu|hf
    · obtain ⟨h,he,_⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h,he⟩
    exact far_outside C hf
  rw [exteriorRatio,uRatio,nearRatio,farRatio,nearMisses,card_sdiff_of_subset hsub,
    Nat.cast_sub (card_le_card hsub),card_union_of_disjoint hd,Nat.cast_add]
  ring

/-- A count allowing overlaps gives an upper bound on any set of sites
reached by discs of a given radius. Centres lie in the enlarged square. -/
theorem covered_count {r N t : ℝ} (hN : SiteCap r N) (Z : Finset Site)
    (h : ∀ z ∈ Z, z ∈ sites t ∧ ∃ d : DiscAddress A, d.size = r ∧
      dist (grid z.1 z.2) d.position ≤ r) :
    (Z.card:ℝ) ≤ (centres (A.largeOrbits r) (t+r)).card * N := by
  let p := centres (A.largeOrbits r) (t+r)
  have hs : Z ⊆ p.biUnion coveredSites := by
    intro z hz
    obtain ⟨hz,d,hd,he⟩ := h z hz
    refine mem_biUnion.mpr ⟨d.key,in_centres.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩,?_⟩
    · rw [key_address]
      exact enlarge (in_sites.mp hz) (by rw [dist_comm]; exact he)
    rw [coveredSites,key_address,mem_discSiteFinset,hd]
    exact he
  have hb : Z.card ≤ ∑ a ∈ p, (coveredSites a).card :=
    (card_le_card hs).trans card_biUnion_le
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  have he : (address a).size = r := (mem_filter.mp (in_centres.mp ha).1).2
  rw [coveredSites,he]
  exact hN _

theorem exterior_count {N : ℝ} (hN : SiteCap C.R N) (t : ℝ) :
    (sites t).card - (centres C.large (t+C.R)).card * N ≤ ((exteriorSites C t).card:ℝ) := by
  have hs : exteriorSites C t ⊆ sites t := filter_subset _ _
  have h : ∀ z ∈ sites t \ exteriorSites C t, z ∈ sites t ∧ ∃ d : DiscAddress A,
      d.size = C.R ∧ dist (grid z.1 z.2) d.position ≤ C.R := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_sdiff.mp hz
    refine ⟨hz,?_⟩
    by_contra! hd
    exact he (mem_filter.mpr ⟨hz,hd⟩)
  have hb := covered_count hN _ h
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hb
  exact sub_le_comm.mp hb

theorem exterior_bound {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {E N : ℝ}
    (he : Tendsto (fun n => exteriorRatio C (t n)) atTop (𝓝 E))
    (hN : SiteCap C.R N) : 1 - C.K*N ≤ E := by
  have h := enlarge_limit (f := fun x => ((centres C.large x).card:ℝ)) (centre_limit C.R) C.R
  apply le_of_tendsto_of_tendsto' ((sites_limit.sub (h.mul_const N)).comp ht) he
  intro n
  have hb := div_le_div_of_nonneg_right (exterior_count C hN (t n))
    (show 0 ≤ 4*(t n)^2 by positivity)
  rw [sub_div,mul_div_right_comm] at hb
  exact hb

/-- The density conclusion of Lemma 6.1. The two estimates overlap at 900. -/
theorem lemma_6_1_density (hR : 75 ≤ C.R) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {E : ℝ} (he : Tendsto (fun n => exteriorRatio C (t n)) atTop (𝓝 E)) :
    (C.R ≤ 900 → 1-C.Q-0.086*C.perimeter ≤ E) ∧
    (900 ≤ C.R → 1-C.Q-0.1073*C.perimeter ≤ E) := by
  obtain ⟨h₁,h₂⟩ := translated_disc_bounds hR
  constructor
  · intro hu
    have hN : SiteCap C.R (Real.pi*C.R^2+2*0.086*Real.pi*C.R) := by
      apply (h₁ hu).mono le_rfl
      linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg C.R),
        mul_le_mul_of_nonneg_right Real.pi_gt_d6.le C.hR.le,C.hR]
    exact le_trans (le_of_eq (by unfold Classes.Q Classes.perimeter; ring))
      (exterior_bound C ht he hN)
  intro hl
  exact le_trans (le_of_eq (by unfold Classes.Q Classes.perimeter; ring))
    (exterior_bound C ht he (h₂ hl))

end
end Critical
end GlobalOptimality
