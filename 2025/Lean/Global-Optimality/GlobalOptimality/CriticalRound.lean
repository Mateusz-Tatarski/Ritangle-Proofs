import GlobalOptimality.CriticalLocal

/-! # Local shell payments for sets of middle-disc addresses -/

namespace GlobalOptimality.Critical
open Finset FinalDensity
open scoped Classical

noncomputable section

variable {A : Arrangement} (C : Classes A)
abbrev Label (A : Arrangement) := Fin A.orbitCount × Period

def asg (a : Label A) := A.assignedSites a.1 a.2
def anchor (a : Label A) := nearest (address a).position
def rounded (p : Finset (Label A)) :=
  p.filter fun a => dist (address a).position (centre (anchor a)) ≤ 0.36

def translated (T : Finset Site) (d : Site) := T.image (fun z => z+d)
def gSites (a : Label A) := translated grant (anchor a)
def tSites (a : Label A) := translated shell (anchor a)

theorem translated_mem (T : Finset Site) (d z : Site) :
    z ∈ translated T d ↔ z-d ∈ T := by
  rw [translated,mem_image]
  exact ⟨fun ⟨_,h,he⟩ => he ▸ by simpa using h, fun h => ⟨z-d,h,sub_add_cancel _ _⟩⟩

theorem translated_card (T : Finset Site) (d : Site) :
    (translated T d).card = T.card := card_image_of_injective _ (add_left_injective _)

theorem translated_inter (T U : Finset Site) (a b : Site) :
    (translated T a ∩ translated U b).card = (T.filter fun p => p-(b-a) ∈ U).card := by
  have he : translated T a ∩ translated U b = translated (T.filter fun p => p-(b-a) ∈ U) a := by
    ext z
    rw [mem_inter, translated_mem,translated_mem,translated_mem,mem_filter]
    rw [show z-a-(b-a) = z-b by abel]
  rw [he,translated_card]

theorem asg_mem (a : Label A) (z : Site) :
    z ∈ asg a ↔ A.siteOwner z = address a := by
  unfold asg Arrangement.assignedSites
  rw [mem_filter, mem_discSiteFinset, A.orbitPosition_address]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have h' := A.siteOwner_covers z
  rw [h] at h'
  exact h'

theorem asg_disjoint (i j : Label A) (hne : i ≠ j) : Disjoint (asg i) (asg j) := by
  rw [disjoint_left]
  intro z hi hj
  exact hne (address_inj (((asg_mem i z).mp hi).symm.trans ((asg_mem j z).mp hj)))

variable {C} {p : Finset (Label A)}

theorem mid_sep (hp : ∀ i ∈ p, (address i).size = C.r)
    {i j : Label A} (hi : i ∈ p) (hj : j ∈ p) (hne : i ≠ j) :
    2*C.r ≤ dist (address i).position (address j).position := by
  have h := DiscAddress.separation (show address i ≠ address j from fun h => hne (address_inj h))
  rw [hp i hi,hp j hj,← two_mul] at h
  exact h

theorem rounded_sep (hr : 17/2 ≤ C.r^2) (hp : ∀ i ∈ p, (address i).size = C.r)
    {i j : Label A} (hi : i ∈ rounded p) (hj : j ∈ rounded p) (hne : i ≠ j) :
    29 ≤ sq (anchor i-anchor j) := by
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  exact rounded_separation hr C.hs' h₁ h₂ (mid_sep hp hi hj hne)

theorem anchor_inj (hr : 17/2 ≤ C.r^2) (hp : ∀ i ∈ p, (address i).size = C.r) :
    Set.InjOn anchor (rounded p : Set (Label A)) := by
  intro i hi j hj he
  by_contra hn
  have h := rounded_sep hr hp hi hj hn
  rw [he,sub_self] at h
  norm_num [sq] at h

theorem grant_hits (hr : 17/2 ≤ C.r^2) (hp : ∀ i ∈ p, (address i).size = C.r)
    (z : Site) : (hits (rounded p) gSites z).card ≤ 2 := by
  by_contra! h
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (hits (rounded p) gSites z).card by omega)
  obtain ⟨a,b,d,hab,had,hbd,he⟩ := card_eq_three.mp hc
  have h0 (i : Label A) (hi : i ∈ s) : i ∈ p ∧ dist (grid z.1 z.2) (address i).position ≤ 3.36 := by
    obtain ⟨h₁,h₂⟩ := (hit_mem _ _ _ _).mp (hs hi)
    obtain ⟨h₁,h₁'⟩ := mem_filter.mp h₁
    exact ⟨h₁, grant_distance h₁' ((translated_mem _ _ _).mp h₂)⟩
  have ha := h0 a (by simp [he])
  have hb := h0 b (by simp [he])
  have hd := h0 d (by simp [he])
  apply no_three_near ha.2 hb.2 hd.2
  · nlinarith [mid_sep hp ha.1 hb.1 hab, C.hs']
  · nlinarith [mid_sep hp hb.1 hd.1 hbd, C.hs']
  · nlinarith [mid_sep hp hd.1 ha.1 had.symm, C.hs']

/-- All sites in the closed disc, with no choice of owner. -/
def coveredSites (a : Label A) :=
  discSiteFinset (address a).position (address a).size

theorem asg_subset (a : Label A) : asg a ⊆ coveredSites a := by
  intro z hz
  have h := A.siteOwner_covers z
  rw [(asg_mem _ _).mp hz] at h
  exact mem_discSiteFinset.mpr h

theorem touched_grant (hr : C.r^2 ≤ 581/64) (hp : ∀ i ∈ p, (address i).size = C.r)
    (a : Label A) (ha : a ∈ rounded p) : coveredSites a ⊆ gSites a := by
  intro z hz
  have hc := mem_discSiteFinset.mp hz
  rw [hp _ (mem_filter.mp ha).1] at hc
  exact (translated_mem _ _ _).mpr (grant_covers hr (mem_filter.mp ha).2 hc)

theorem asg_covered (hr : C.r^2 ≤ 581/64) (hp : ∀ i ∈ p, (address i).size = C.r)
    (a : Label A) (ha : a ∈ rounded p) : asg a ⊆ gSites a :=
  (asg_subset a).trans (touched_grant hr hp a ha)

theorem round_payment (hr : 17/2 ≤ C.r^2) (hp : ∀ i ∈ p, (address i).size = C.r)
    (a : Label A) (ha : a ∈ rounded p) :
    2*(gSites a).card ≤ 60 + shared (rounded p) gSites a +
      (tSites a \ (rounded p).biUnion gSites).card := by
  let f := fun i : Label A => anchor i - anchor a
  let q := (rounded p).erase a
  let s := q.image f
  have hf : Set.InjOn f q := by
    intro i hi j hj he
    exact anchor_inj hr hp (mem_of_mem_erase hi) (mem_of_mem_erase hj)
      (sub_left_inj.mp he)
  have hs : separated s := by
    intro i hi j hj hne
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    have h := rounded_sep hr hp (mem_of_mem_erase hi') (mem_of_mem_erase hj') (ne_of_apply_ne f hne)
    simpa [f] using h
  have hs' : ∀ i ∈ s, 29 ≤ sq i := by
    intro i hi
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    exact rounded_sep hr hp (mem_of_mem_erase hi') ha (mem_erase.mp hi').1
  have ht : ∑ d ∈ s, overlap grant d ≤ shared (rounded p) gSites a := by
    rw [sum_image hf]
    exact sum_le_sum fun i _ => (translated_inter grant grant _ _).symm.le
  have hw : 12 ≤ (tSites a \ (rounded p).biUnion gSites).card + ∑ d ∈ s, overlap shell d := by
    have hc : tSites a ⊆ (tSites a \ (rounded p).biUnion gSites) ∪
        q.biUnion (fun i => tSites a ∩ gSites i) := by
      intro z hz
      by_cases h : z ∈ (rounded p).biUnion gSites
      · obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp h
        have hn : i ≠ a := by
          intro he
          subst i
          have h1 := (shell_mem _).mp ((translated_mem _ _ _).mp hz)
          have h2 := (grant_mem _).mp ((translated_mem _ _ _).mp hzi)
          omega
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_erase.mpr ⟨hn,hi⟩,mem_inter.mpr ⟨hz,hzi⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    have h1 := (card_le_card hc).trans (card_union_le _ _)
    rw [tSites,translated_card,shell_card] at h1
    rw [sum_image hf]
    apply h1.trans
    apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    exact sum_le_sum fun i _ => (translated_inter shell grant _ _).le
  have h := rounded_charge s hs hs' _ _ hw ht
  rw [gSites,translated_card,grant_card]
  omega


theorem unround_general (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ i ∈ p, (address i).size = C.r)
    (a : Label A) (ha : a ∈ p \ rounded p) (S : Finset Site) (hS : S ⊆ coveredSites a) :
    2*(S \ (rounded p).biUnion gSites).card +
      ∑ j ∈ rounded p, ((S \ (rounded p).biUnion gSites) ∩ tSites j).card ≤ 69 := by
  let q := rounded p
  let F := S \ q.biUnion gSites
  let s := q.image anchor
  let owner := fun d => if he : ∃ i ∈ q, anchor i = d then (address he.choose).position else 0
  have hi := anchor_inj hr hp
  have he (i : Label A) (hi' : i ∈ q) : owner (anchor i) = (address i).position := by
    unfold owner
    have h : ∃ j ∈ q, anchor j = anchor i := ⟨i,hi',rfl⟩
    rw [dite_eq_left h, hi h.choose_spec.1 hi' h.choose_spec.2]
  have ha' := mem_sdiff.mp ha
  have ha0 : 0.36 < dist (address a).position (centre (nearest (address a).position)) :=
    lt_of_not_ge (fun h => ha'.2 (mem_filter.mpr ⟨ha'.1,h⟩))
  have h₁ : 2*F.card + ∑ d ∈ s, shellHits F d ≤ 69 := by
    apply unrounded_charge hr C.hs' hr' ha0 F s owner
    · intro z hz
      have h := mem_discSiteFinset.mp (hS (mem_sdiff.mp hz).1)
      rw [hp a ha'.1] at h
      exact h
    · intro z hz d hd he'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨j,hj,(translated_mem _ _ _).mpr he'⟩)
    · intro d hd
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hd
      rw [he i hi']
      exact (mem_filter.mp hi').2
    · intro d hd e he' hne
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hd
      obtain ⟨j,hj',rfl⟩ := mem_image.mp he'
      rw [he i hi',he j hj']
      exact mid_sep hp (mem_filter.mp hi').1 (mem_filter.mp hj').1 (ne_of_apply_ne anchor hne)
    · intro d hd
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hd
      rw [he i hi']
      exact mid_sep hp ha'.1 (mem_filter.mp hi').1 (by intro h; subst i; exact ha'.2 hi')
  rw [sum_image hi] at h₁
  refine le_trans (Nat.add_le_add_left ?_ _) h₁
  apply sum_le_sum
  intro j _
  unfold tSites shellHits
  rw [show F ∩ translated shell (anchor j) = F.filter (fun z => z-anchor j ∈ shell) by
    ext z; rw [mem_inter,translated_mem,mem_filter]]

theorem unround_payment (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ i ∈ p, (address i).size = C.r)
    (a : Label A) (ha : a ∈ p \ rounded p) :
    2*(asg a \ (rounded p).biUnion gSites).card +
      ∑ j ∈ rounded p, ((asg a \ (rounded p).biUnion gSites) ∩ tSites j).card ≤ 69 :=
  unround_general hr hr' hp a ha _ (asg_subset a)

end
end GlobalOptimality.Critical
