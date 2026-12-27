import GlobalOptimality.InitialArea
import GlobalOptimality.Saturation
import GlobalOptimality.VoronoiDegree

/-! # Support packing and final charges

The original packing is restricted to the middle and large classes.
The filler radius and the reference length in the density comparison
are fixed by the selected row. Only local face estimates and the site
cap for the large disc are needed after the Voronoi construction.
-/

namespace GlobalOptimality
open Finset

noncomputable section

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

def relevant := C.classes.middle ∪ C.classes.large

theorem relevant_radius (i : Fin A.orbitCount) (hi : i ∈ C.relevant) :
    C.classes.r ≤ A.radius i := by
  rcases mem_union.mp hi with h | h
  · exact (mem_filter.mp h).2.ge
  · exact C.classes.hrR.le.trans_eq (mem_filter.mp h).2.symm

theorem packing_extension {b : ℝ} (hb : 0 < b) (hb' : b ≤ C.classes.r) :
    ∃ X : Finset ℂ, ∃ P : SupportedPacking A (C.relevant ⊕ X),
      P.b = b ∧
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧ P.radius (.inl i) = A.radius i) ∧
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = b) := by
  have hi : C.largest ∈ C.relevant :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact A.saturated_packing ⟨C.largest,hi⟩ hb (fun i h => hb'.trans (C.relevant_radius i h))

theorem small_assigned (hs : C.classes.s < 1) (i : Fin A.orbitCount)
    (h : A.radius i = C.classes.s) (g : ℤ × ℤ) :
    ((A.assignedSites i g).card : ℝ) ≤ 4 := by
  classical
  have hb : (A.assignedSites i g).card ≤ (discSiteFinset (A.orbitPosition i g) C.classes.s).card := by
    rw [← h]
    exact card_filter_le _ _
  exact (Nat.cast_le.mpr hb).trans (SiteCap.small hs _)

end Candidate

namespace FinalDensity
variable {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    {I : Incidences A F} (L : Allocation A F I S)

theorem Allocation.credit_bound (i : Fin A.orbitCount) :
    ∃ M, ∀ g, |L.credit i g| ≤ M := by
  classical
  choose M hM using L.cost_bound
  refine ⟨∑ j, M j, fun g => ?_⟩
  unfold Allocation.credit
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  split
  · exact hM j _
  · exact (abs_nonneg _).trans (hM j 0) |>.trans' (by simp)

theorem assigned_bound (A : Arrangement) (i : Fin A.orbitCount) :
    ∃ M : ℝ, ∀ g, |((A.assignedSites i g).card : ℝ)| ≤ M := by
  classical
  refine ⟨Real.pi*(A.radius i+Real.sqrt (1/2))^2, fun g => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
    (discSiteFinset_card_le_tile_area _ (A.radius_pos _).le)

def vertexWeight (R v : ℝ) (r : Row) (i : Fin A.orbitCount) (g : Period) : ℝ :=
  (if A.radius i = R then largeCost R v r.cLower
    else ((A.assignedSites i g).card - (4:ℝ)) / (r.rate : ℝ)) + L.credit i g

theorem vertexWeight_bounded (R v : ℝ) (r : Row) (i : Fin A.orbitCount) :
    ∃ M, ∀ g, |vertexWeight L R v r i g| ≤ M := by
  obtain ⟨M,hM⟩ := L.credit_bound i
  obtain ⟨N,hN⟩ := assigned_bound A i
  refine ⟨|largeCost R v r.cLower| + (N+4)/|(r.rate:ℝ)| + M, fun g => ?_⟩
  have hp : 0 ≤ N := (abs_nonneg _).trans (hN g)
  unfold vertexWeight
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (hM g)
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rw [abs_div]
    have h := div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hN g) (by norm_num : |(4:ℝ)| ≤ 4)))
      (abs_nonneg (r.rate:ℝ))
    exact h.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem Row.rate_pos {U γ g : ℕ} {r : Row} (h : r.check U γ g = true) : 0 < (r.rate : ℝ) := by
  unfold Row.check at h
  exact_mod_cast (of_decide_eq_true h).1

/-- The local charge and the matching payments on directed short sides
give the global density estimate. The reference length is the square
root of the row's lower endpoint. -/
theorem exclude_local {R q : ℝ} {b : Band} {r : Row}
    (hR : 0 < R) (hb : b ∈ bands) (hband : b.Contains R)
    (hcheck : r.check b.upper b.gamma b.gap = true)
    (hsmall : ∀ i, 0.707 ≤ A.radius i)
    (hlarge : SiteCap R (3.141592 * R^2 + (b.gamma : ℝ)/1000 * R))
    (fan : ∀ i, VoronoiFan A R i) (hfan : ∀ i, ValidFan (fan i))
    (hlocal : ∀ f g, I.payment (vertexWeight L R (Real.sqrt (r.low/262144 : ℝ)) r) f g ≤ I.area f)
    (hedge : let v := Real.sqrt (r.low/262144 : ℝ)
             let D := R + r.uLower*v
             (r.credit : ℝ) * (∑ i ∈ A.largeOrbits R, (fan i).deficit D (D^2/R^2/√3)) ≤
              ∑ j, I.edgeCost j) :
    A.score < 322.23 := by
  let v := Real.sqrt (r.low/262144 : ℝ)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hvq : (r.low : ℝ) ≤ 262144*v^2 := by
    rw [show v^2 = r.low/262144 from Real.sq_sqrt (by positivity)]
    linarith
  have hsite (i : Fin A.orbitCount) (g : Period) :
      if A.radius i = R then largeCost R v r.cLower ≤ vertexWeight L R v r i g - L.credit i g
      else ((A.assignedSites i g).card - (4:ℝ)) / (r.rate : ℝ) ≤
        vertexWeight L R v r i g - L.credit i g := by
    simp only [vertexWeight, add_sub_cancel_right]
    split <;> exact le_rfl
  obtain ⟨data⟩ := from_local_estimates (q := q) (b := b) I L hR (Row.rate_pos hcheck)
    v _ _ hv hvq le_rfl hlarge fan (voronoi_degree hR hfan) le_rfl
    _ (vertexWeight_bounded L R v r) hlocal hsite hedge
  exact Row.excludes hcheck ((data.raw hR hsmall hb hband).normalize hcheck hR hband.2.le)

end FinalDensity
end
end GlobalOptimality
