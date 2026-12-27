import GlobalOptimality.TrappedGrants
import GlobalOptimality.OwnerDensity

/-! # Allocation of trapped-disc deductions

Each occupant has a slot for its own unused allowance and one for
each potentially granting middle centre. For each translate the
second kind of slot charges only the sites reserved at that centre.
-/

namespace GlobalOptimality.FinalDensity
open Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} {F : Type} [Fintype F] {s r : ℝ}

structure Occupants (A : Arrangement) (F : Type) (s : ℝ) where
  discs : F → Finset (DiscAddress A)
  radius : ∀ f d, d ∈ discs f → d.size = s
  disjoint : ∀ f f' g g' d d', d ∈ discs f → d' ∈ discs f' →
    d.translate g = d'.translate g' → f = f' ∧ g = g'

namespace Occupants
variable (O : Occupants A F s) (G : Grants A r)

def sources (d : DiscAddress A) : Finset (DiscAddress A) :=
  insert d ((A.finite_positions_in_closedBall d.position (s+1.02*r)).toFinset.filter
    (fun e => e.size = r))

theorem mem_sources (d e : DiscAddress A) :
    e ∈ sources (s := s) (r := r) d ↔
      e = d ∨ (e.size = r ∧ dist e.position d.position ≤ s+1.02*r) := by
  rw [sources,mem_insert,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall,and_comm]

def list (O : Occupants A F s) (r : ℝ) :=
  univ.sigma (fun f => (O.discs f).sigma (sources (s := s) (r := r)))

abbrev Slot (O : Occupants A F s) (r : ℝ) := ↥(O.list r)

variable {O}

def Slot.face (j : O.Slot r) : F := j.val.1
def Slot.owner (j : O.Slot r) : DiscAddress A := j.val.2.1
def Slot.source (j : O.Slot r) : DiscAddress A := j.val.2.2

theorem Slot.owner_mem (j : O.Slot r) : j.owner ∈ O.discs j.face :=
  (mem_sigma.mp (mem_sigma.mp j.property).2).1

theorem Slot.source_mem (j : O.Slot r) : j.source ∈ sources (s := s) (r := r) j.owner :=
  (mem_sigma.mp (mem_sigma.mp j.property).2).2

theorem Slot.ext (j k : O.Slot r) (hf : j.face = k.face) (hd : j.owner = k.owner)
    (he : j.source = k.source) : j = k := by
  apply Subtype.ext
  exact Sigma.ext hf (heq_of_eq (Sigma.ext hd (heq_of_eq he)))

def cost (G : Grants A r) (j : O.Slot r) (g : Period) : ℝ :=
  if j.source = j.owner then 4 - (assigned (j.owner.translate g)).card
  else (reservedBy G (j.owner.translate g) (j.source.translate g)).card

theorem cost_bound (j : O.Slot r) : ∃ M, ∀ g, |cost G j g| ≤ M := by
  have h := FinalDensity.assigned_bound A j.owner.index
  obtain ⟨M,hM⟩ := h
  refine ⟨4+M, fun g => ?_⟩
  let d := j.owner.translate g
  have hc : |((assigned d).card:ℝ)| ≤ M := hM (d.i,d.j)
  unfold cost
  split
  · apply (abs_sub _ _).trans
    exact add_le_add (by norm_num) hc
  · rw [abs_of_nonneg (by positivity)]
    have h' : (reservedBy G d (j.source.translate g)).card ≤ (assigned d).card :=
      card_filter_le _ _
    exact (Nat.cast_le.mpr h').trans (by linarith [le_abs_self ((assigned d).card:ℝ)])

theorem address_at (d : DiscAddress A) (g : Period) :
    d.translate (g-(d.i,d.j)) = ⟨d.index,g.1,g.2⟩ := by
  rcases d with ⟨i,x,y⟩
  simp [DiscAddress.translate]

theorem offset_eq (d : DiscAddress A) (g : Period) (e : DiscAddress A) (he : d.translate g = e) :
    (d.i,d.j)+g = (e.i,e.j) := by
  rw [← he]
  rfl

theorem recover {d e : DiscAddress A} {g : Period} (h : d.translate g = e.translate g) :
    d = e := by
  have h' := congrArg (fun a => DiscAddress.translate a (-g)) h
  rw [← d.translate_cancel (-g), ← e.translate_cancel (-g), neg_neg, h]

theorem Slot.source_class (j : O.Slot r) : j.source.size = s ∨ j.source.size = r := by
  rcases (mem_sources ..).mp j.source_mem with h | h
  · exact Or.inl (h ▸ O.radius _ _ j.owner_mem)
  · exact Or.inr h.1

def offset (j : O.Slot r) : Period := (j.source.i,j.source.j)

theorem same_slot {j k : O.Slot r} {g : Period} (h : j.source.index = k.source.index)
    (he : j.owner.translate (g-offset j) = k.owner.translate (g-offset k)) :
    j = k := by
  obtain ⟨hf,hg⟩ := O.disjoint _ _ _ _ _ _ j.owner_mem k.owner_mem he
  rw [hg] at he
  refine Slot.ext _ _ hf (recover he) ?_
  have h₁ : offset j = offset k := by
    exact sub_right_inj.mp hg
  exact DiscAddress.key_inj (Prod.ext h h₁)

theorem small_bound (h : s < r) (hs : s < 1) (i : Fin A.orbitCount) (g : Period)
    (hi : A.radius i = s) :
    (∑ j : O.Slot r, if j.source.index = i then cost G j (g-offset j) else 0) ≤
      4-(A.assignedSites i g).card := by
  have hc : ((A.assignedSites i g).card:ℝ) ≤ 4 := by
    have hsub : (A.assignedSites i g).card ≤ (discSiteFinset (A.orbitPosition i g) s).card := by
      rw [← hi]
      exact card_filter_le _ _
    exact (Nat.cast_le.mpr hsub).trans (SiteCap.small hs _)
  let J := univ.filter (fun j : O.Slot r => j.source.index = i)
  have hmem (j : O.Slot r) (hj : j ∈ J) : j.source = j.owner := by
    rcases (mem_sources ..).mp j.source_mem with he | he
    · exact he
    · have h' := he.1
      rw [DiscAddress.size,(mem_filter.mp hj).2,hi] at h'
      exact (h.ne h').elim
  have hcard : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    have he := (mem_filter.mp hj).2
    have he' := (mem_filter.mp hk).2
    apply same_slot (he.trans he'.symm) (g := g)
    rw [← hmem j hj,← hmem k hk,offset,offset,address_at,address_at,he,he']
  rw [← sum_filter]
  change ∑ j ∈ J, cost G j (g-offset j) ≤ _
  calc
    _ = ∑ _j ∈ J, (4-(A.assignedSites i g).card : ℝ) := by
      apply sum_congr rfl
      intro j hj
      unfold cost
      rw [ite_eq_left (hmem j hj),← hmem j hj,offset,address_at,(mem_filter.mp hj).2]
      rfl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hc) (by exact_mod_cast hcard)

theorem middle_bound (h : s < r) (i : Fin A.orbitCount) (g : Period)
    (hi : A.radius i = r) :
    (∑ j : O.Slot r, if j.source.index = i then cost G j (g-offset j) else 0) ≤
      ((G.reserved ⟨i,g.1,g.2⟩).card - (A.assignedSites i g).card : ℝ) := by
  let J := univ.filter (fun j : O.Slot r => j.source.index = i)
  let d : DiscAddress A := ⟨i,g.1,g.2⟩
  let sites := fun j : O.Slot r => reservedBy G (j.owner.translate (g-offset j)) d
  have he (j : O.Slot r) (hj : j ∈ J) : j.source ≠ j.owner := by
    intro he
    have h' := O.radius _ _ j.owner_mem
    rw [← he,DiscAddress.size,(mem_filter.mp hj).2,hi] at h'
    exact h.ne h'.symm
  have hdis : (J : Set (O.Slot r)).PairwiseDisjoint sites := by
    intro j hj k hk hne
    change Disjoint (sites j) (sites k)
    rw [disjoint_left]
    intro z hz hz'
    have he' := (assigned_mem.mp (mem_filter.mp hz).1).1.symm.trans
      (assigned_mem.mp (mem_filter.mp hz').1).1
    exact hne (same_slot ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) he')
  have hsub : J.biUnion sites ⊆ G.reserved d \ assigned d := by
    intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact reservedBy_subset G (show (j.owner.translate (g-offset j)).size ≠ r from
      (O.radius _ _ j.owner_mem).trans_ne h.ne) hj
  have hc : assigned d ⊆ G.reserved d := G.reserved_assigned i g hi
  have hc' := card_le_card hsub
  rw [card_biUnion hdis,card_sdiff_of_subset hc] at hc'
  rw [← sum_filter]
  change ∑ j ∈ J, cost G j (g-offset j) ≤ _
  calc
    _ = ∑ j ∈ J, ((sites j).card:ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [cost,ite_eq_right (he j hj),offset,address_at,(mem_filter.mp hj).2]
      rfl
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      have hc'' := Nat.cast_le (α := ℝ) |>.mpr hc'
      rw [Nat.cast_sub (card_le_card hc)] at hc''
      exact hc''

def losses (O : Occupants A F s) (G : Grants A r) (h : s < r) (hs : s < 1) :
    TrappedLosses A F (O.Slot r) s G where
  face := Slot.face
  index := fun j => j.source.index
  offset := offset
  cost := cost G
  bound := cost_bound G
  allowed := Slot.source_class
  capacity := small_bound G h hs
  reserved := middle_bound G h

theorem source_total (d : DiscAddress A) (hd : d.size = s) (h : s < r) (g : Period) :
    (∑ e ∈ sources (s := s) (r := r) d,
      if e = d then (4-(assigned (d.translate g)).card : ℝ)
      else ((reservedBy G (d.translate g) (e.translate g)).card:ℝ)) =
      4-((unused G (d.translate g)).card:ℝ) := by
  let U := (sources (s := s) (r := r) d).image (fun e => e.translate g)
  have hc : ∀ z ∈ assigned (d.translate g), (∃ e, z ∈ G.sites e) → G.preferred z ∈ U := by
    intro z hz hg
    let e := G.preferred z
    have hp : z ∈ G.sites e := G.preferred_mem hg
    refine mem_image.mpr ⟨e.translate (-g), (mem_sources ..).mpr (Or.inr ⟨G.radius e ⟨z,hp⟩,?_⟩),
      e.translate_cancel g⟩
    have ht := (assigned_mem.mp hz).2
    change _ ≤ d.size at ht
    have he := G.outer _ _ hp
    have hdist : dist (e.translate (-g)).position d.position =
        dist e.position (d.translate g).position := by
      rw [DiscAddress.translate_position,DiscAddress.translate_position,map_neg,dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    rw [hd] at ht
    rw [hdist]
    linarith [dist_triangle e.position (grid z.1 z.2) (d.translate g).position]
  have hsum := reservedBy_sum G (d.translate g) U hc
  unfold U at hsum
  rw [sum_image (fun _ _ _ _ he => recover he)] at hsum
  have hreal := congrArg (fun n : ℕ => (n:ℝ)) hsum
  push_cast at hreal
  have hz : (reservedBy G (d.translate g) (d.translate g)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have he := (mem_filter.mp (mem_filter.mp hz).2).1
    exact h.ne (hd.symm.trans (G.radius (d.translate g) ⟨z,he⟩))
  have he : d ∈ sources (s := s) (r := r) d := (mem_sources ..).mpr (Or.inl rfl)
  have h₁ : (∑ e ∈ sources (s := s) (r := r) d,
      if e = d then (4-(assigned (d.translate g)).card : ℝ)
      else ((reservedBy G (d.translate g) (e.translate g)).card:ℝ)) =
      ∑ e ∈ sources (s := s) (r := r) d, ((reservedBy G (d.translate g) (e.translate g)).card:ℝ) +
        ∑ e ∈ sources (s := s) (r := r) d, if e = d then (4-(assigned (d.translate g)).card : ℝ) else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases H : e = d
    · simp [H,hz]
    · simp [H]
  rw [h₁,sum_ite_eq' _ _ _,ite_eq_left he]
  linarith

theorem total (O : Occupants A F s) (G : Grants A r) (h : s < r) (hs : s < 1)
    (f : F) (g : Period) :
    (∑ j, if (O.losses G h hs).face j = f then (O.losses G h hs).cost j g else 0) =
      ∑ d ∈ O.discs f, (4-((unused G (d.translate g)).card:ℝ)) := by
  let u := fun (x : Sigma (fun _ : F => Sigma (fun _ : DiscAddress A => DiscAddress A))) =>
    if x.1 = f then
      if x.2.2 = x.2.1 then (4-(assigned (x.2.1.translate g)).card : ℝ)
      else ((reservedBy G (x.2.1.translate g) (x.2.2.translate g)).card:ℝ)
    else 0
  change ∑ j : O.Slot r, u j.val = _
  rw [sum_coe_sort (O.list r) u]
  unfold list
  rw [sum_sigma,sum_eq_single f]
  · rw [sum_sigma]
    exact sum_congr rfl fun d hd => by simpa [u] using source_total G d (O.radius _ _ hd) h g
  · intro j _ hj
    simp [u,hj]
  · simp

end Occupants
end
end GlobalOptimality.FinalDensity
