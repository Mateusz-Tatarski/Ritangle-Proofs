import GlobalOptimality.GrantMesh

/-! # Unused capacity inside a short triangle

The physical owner of a site is the one selected for the covering.
A site granted by a middle disc has a second, unique reservation.
Only sites outside the grants can use both the small-disc allowance
and the count of remaining interior sites.
-/

namespace GlobalOptimality.FinalDensity
open Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} {r : ℝ} (G : Grants A r)

def assigned (d : DiscAddress A) := A.assignedSites d.index (d.i,d.j)
def unused (G : Grants A r) (d : DiscAddress A) :=
  (assigned d).filter fun z => ¬ ∃ e, z ∈ G.sites e
def reservedBy (G : Grants A r) (d e : DiscAddress A) :=
  (assigned d).filter fun z => z ∈ G.reserved e

theorem assigned_mem {d : DiscAddress A} {z : Site} :
    z ∈ assigned d ↔ A.siteOwner z = d ∧ dist (grid z.1 z.2) d.position ≤ d.size := by
  rw [assigned, Arrangement.assignedSites, mem_filter, mem_discSiteFinset, A.orbitPosition_address]
  exact and_comm

theorem assigned_disjoint {d e : DiscAddress A} (hne : d ≠ e) :
    Disjoint (assigned d) (assigned e) := by
  rw [disjoint_left]
  exact fun _ hd he => hne ((assigned_mem.mp hd).1.symm.trans (assigned_mem.mp he).1)

theorem inside_occupant {F : ShortFace} (data : F.Realization A) {d : DiscAddress A}
    (hd : d ∈ F.occupants A) {z : Site} (hz : z ∈ assigned d) :
    grid z.1 z.2 ∈ F.interior := by
  have h := ShortFace.mem_occupants.mp hd
  have sep : ∀ i, F.r+d.size ≤ dist d.position (F.vertices i) := by
    intro i
    rw [← data.pos, ← data.radius, add_comm]
    exact DiscAddress.separation (by
      intro he
      have hr : F.s = F.r := h.1.symm.trans ((congrArg DiscAddress.size he).trans (data.radius i))
      have hpos := h.2
      rw [he, data.pos] at hpos
      have hv : ∀ j, 0 < F.vertices.coord j (F.vertices i) := hpos
      obtain ⟨j,hj⟩ := exists_ne i
      specialize hv j
      simp [hj] at hv)
  exact F.trapped (data.least d) sep h.2 (by rw [dist_self]; exact (data.least d).trans' F.s_pos.le)
    (Metric.mem_closedBall.mpr (assigned_mem.mp hz).2)

theorem unused_bound {F : ShortFace} (G : Grants A F.r) (data : F.Realization A) (M : ℕ)
    (hM : ∀ t : Finset Site, (∀ z ∈ t, grid z.1 z.2 ∈ F.interior ∧
        ∀ i, z ∉ G.sites (data.v i)) → t.card ≤ M) :
    ∑ d ∈ F.occupants A, (unused G d).card ≤ M := by
  have hpair : ((F.occupants A : Finset (DiscAddress A)) : Set (DiscAddress A)).PairwiseDisjoint
      (unused G) := by
    intro d _ e _ hne
    exact (assigned_disjoint hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_biUnion hpair]
  apply hM
  intro z hz
  obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
  obtain ⟨ha,hg⟩ := mem_filter.mp hz
  exact ⟨inside_occupant data hd ha, fun i h => hg ⟨data.v i,h⟩⟩

theorem unused_charge {F : ShortFace} (G : Grants A F.r) (data : F.Realization A) (hs : F.s < 1)
    {t₀ M : ℕ} (ht : t₀ ≤ (F.occupants A).card)
    (hM : ∀ t : Finset Site, (∀ z ∈ t, grid z.1 z.2 ∈ F.interior ∧
        ∀ i, z ∉ G.sites (data.v i)) → t.card ≤ M) :
    (4*t₀-M : ℕ) ≤ ∑ d ∈ F.occupants A, (4 - (unused G d).card) := by
  have h₁ := unused_bound G data M hM
  have h₂ : ∑ d ∈ F.occupants A, ((unused G d).card + (4 - (unused G d).card)) =
      ∑ _d ∈ F.occupants A, 4 := by
    apply sum_congr rfl
    intro d hd
    have h := ShortFace.mem_occupants.mp hd
    have hsub : unused G d ⊆ discSiteFinset d.position d.size :=
      fun _ hz => mem_discSiteFinset.mpr (assigned_mem.mp (mem_filter.mp hz).1).2
    have hcap : (discSiteFinset d.position d.size).card ≤ 4 := by
      exact_mod_cast SiteCap.small (h.1.trans_lt hs) d.position
    have he := (card_le_card hsub).trans hcap
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h₂
  omega

/-- A reservation charged to an occupant is distinct from every site
assigned to the middle disc itself. -/
theorem reservedBy_subset {d e : DiscAddress A} (hd : d.size ≠ r) :
    reservedBy G d e ⊆ G.reserved e \ assigned e := by
  intro z hz
  obtain ⟨ha,hg⟩ := mem_filter.mp hz
  refine mem_sdiff.mpr ⟨hg,fun hb => ?_⟩
  have he : d = e := (assigned_mem.mp ha).1.symm.trans (assigned_mem.mp hb).1
  exact hd ((congrArg DiscAddress.size he).trans (G.radius _ ⟨z,(mem_filter.mp hg).1⟩))

theorem reservedBy_sum (d : DiscAddress A) (U : Finset (DiscAddress A))
    (hcover : ∀ z ∈ assigned d, (∃ e, z ∈ G.sites e) → G.preferred z ∈ U) :
    (unused G d).card + ∑ e ∈ U, (reservedBy G d e).card = (assigned d).card := by
  have hdis : (U : Set (DiscAddress A)).PairwiseDisjoint (reservedBy G d) := by
    intro a _ b _ hne
    change Disjoint (reservedBy G d a) (reservedBy G d b)
    rw [disjoint_left]
    intro z hz hw
    have h₁ := (mem_filter.mp (mem_filter.mp hz).2).2
    have h₂ := (mem_filter.mp (mem_filter.mp hw).2).2
    exact hne (h₁.symm.trans h₂)
  have he : unused G d ∪ U.biUnion (reservedBy G d) = assigned d := by
    ext z
    constructor
    · intro hz
      rcases mem_union.mp hz with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨e,_,he⟩ := mem_biUnion.mp h
        exact (mem_filter.mp he).1
    · intro hz
      by_cases h : ∃ e, z ∈ G.sites e
      · exact mem_union_right _ (mem_biUnion.mpr ⟨G.preferred z, hcover z hz h,
          mem_filter.mpr ⟨hz,mem_filter.mpr ⟨G.preferred_mem h,rfl⟩⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
  have hd : Disjoint (unused G d) (U.biUnion (reservedBy G d)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hz).2 ⟨e,(mem_filter.mp (mem_filter.mp he).2).1⟩
  rw [← he, card_union_of_disjoint hd, card_biUnion hdis]

end
end GlobalOptimality.FinalDensity
