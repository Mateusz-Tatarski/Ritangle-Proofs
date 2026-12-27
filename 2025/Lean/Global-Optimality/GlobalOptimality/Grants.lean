import GlobalOptimality.FaceCharges
import GlobalOptimality.FinalPacking

/-! # Grant overlap accounting

An assigned site is unavailable as a deduction at its owner. On an
edge joining two grants, each shared site can be charged to a vertex
which does not own it. The three-disc separation bound ensures the
losses assigned to a particular vertex have disjoint sets of sites.
-/

namespace GlobalOptimality.FinalDensity
open Finset
noncomputable section

abbrev Site := ℤ × ℤ

variable {A : Arrangement}

structure Grants (A : Arrangement) (r : ℝ) where
  pos : 0 < r
  sites : DiscAddress A → Finset Site
  radius : ∀ d, (sites d).Nonempty → d.size = r
  outer : ∀ d, ∀ z ∈ sites d, dist d.position (grid z.1 z.2) ≤ 1.02*r
  covers : ∀ d, d.size = r → discSiteFinset d.position r ⊆ sites d

namespace Grants
variable {r : ℝ} (G : Grants A r)

theorem no_triple {d e f : DiscAddress A} (hde : d ≠ e) (hef : e ≠ f) (hfd : f ≠ d)
    {z : Site} (hd : z ∈ G.sites d) (he : z ∈ G.sites e) (hf : z ∈ G.sites f) : False := by
  have h₁ := DiscAddress.separation hde
  have h₂ := DiscAddress.separation hef
  have h₃ := DiscAddress.separation hfd
  rw [G.radius d ⟨z,hd⟩, G.radius e ⟨z,he⟩, G.radius f ⟨z,hf⟩, ← two_mul] at *
  exact FaceCharges.no_triple_grant G.pos h₁ h₂ h₃ (G.outer d z hd)
    (G.outer e z he) (G.outer f z hf)

/-- Preserve the actual owner if it grants the site. Otherwise reserve
one grant for the site, even if it is only a mesh overestimate. -/
def preferred (z : Site) : DiscAddress A := by
  classical
  exact if z ∈ G.sites (A.siteOwner z) then A.siteOwner z
    else if h : ∃ d, z ∈ G.sites d then h.choose else A.siteOwner z

theorem preferred_mem {z : Site} (hz : ∃ d, z ∈ G.sites d) :
    z ∈ G.sites (G.preferred z) := by
  classical
  unfold preferred
  split
  · assumption
  · exact hz.choose_spec

def reserved (d : DiscAddress A) : Finset Site := by
  classical
  exact (G.sites d).filter (fun z => G.preferred z = d)

theorem reserved_assigned (i : Fin A.orbitCount) (g : Period) (hi : A.radius i = r) :
    A.assignedSites i g ⊆ G.reserved ⟨i,g.1,g.2⟩ := by
  classical
  intro z hz
  obtain ⟨hpos,howner⟩ := mem_filter.mp hz
  rw [hi, A.orbitPosition_address] at hpos
  have h : z ∈ G.sites (A.siteOwner z) := by
    rw [howner]
    exact G.covers ⟨i,g.1,g.2⟩ hi hpos
  rw [reserved, mem_filter, preferred, ite_eq_left h, ← howner]
  exact ⟨h,rfl⟩

def lossSites (d e : DiscAddress A) : Finset Site := by
  classical
  exact (G.sites d ∩ G.sites e).filter (fun z => G.preferred z ≠ d)

theorem loss_mem {d e : DiscAddress A} {z : Site} :
    z ∈ G.lossSites d e ↔ z ∈ G.sites d ∧ z ∈ G.sites e ∧ G.preferred z ≠ d := by
  classical
  simp [lossSites, and_assoc]

theorem loss_disjoint {d e f : DiscAddress A} (hde : d ≠ e) (hdf : d ≠ f)
    (hef : e ≠ f) : Disjoint (G.lossSites d e) (G.lossSites d f) := by
  rw [disjoint_left]
  intro z h₁ h₂
  obtain ⟨hd,he,_⟩ := G.loss_mem.mp h₁
  exact G.no_triple hde hef hdf.symm hd he (G.loss_mem.mp h₂).2.1

theorem overlap {d e : DiscAddress A} (hde : d ≠ e) :
    (G.sites d ∩ G.sites e).card ≤ (G.lossSites d e).card + (G.lossSites e d).card := by
  apply le_trans _ (card_union_le (G.lossSites d e) (G.lossSites e d))
  apply card_le_card
  intro z hz
  obtain ⟨hd,he⟩ := mem_inter.mp hz
  by_cases h : G.preferred z = d
  · exact mem_union_right _ (G.loss_mem.mpr ⟨he,hd,h.trans_ne hde⟩)
  · exact mem_union_left _ (G.loss_mem.mpr ⟨hd,he,h⟩)

/-- Each ordered pair is used once in this accounting. The two
occurrences in the triangulation carry one half of the charge each. -/
theorem owner_loss_bound (i : Fin A.orbitCount) (g : Period)
    (adj : Finset (DiscAddress A)) (hn : ∀ e ∈ adj, DiscAddress.mk i g.1 g.2 ≠ e) :
    let d := DiscAddress.mk i g.1 g.2
    (G.reserved d).card + (∑ e ∈ adj, (G.lossSites d e).card) ≤ (G.sites d).card := by
  classical
  intro d
  let U := adj.biUnion (G.lossSites d)
  have hU : (adj : Set (DiscAddress A)).PairwiseDisjoint (G.lossSites d) :=
    fun _ he _ hf hef => G.loss_disjoint (hn _ he) (hn _ hf) hef
  have hsub : G.reserved d ∪ U ⊆ G.sites d := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨e,_,he⟩ := mem_biUnion.mp h
      exact (G.loss_mem.mp he).1
  have hd : Disjoint (G.reserved d) U := by
    rw [disjoint_left]
    intro z hz hu
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hu
    exact (G.loss_mem.mp he).2.2 (mem_filter.mp hz).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_biUnion hU] at h
  exact h

end Grants
end
end GlobalOptimality.FinalDensity
