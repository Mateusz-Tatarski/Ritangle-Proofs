import GlobalOptimality.WeightedRepairs

/-! # Counting repair credits at marked sites

Assign a mark to the physical small owner of a missed site, or to a
middle vertex reserving an extra partner. Strict face interiors are
disjoint across all translated support triangles. This gives disjoint
site sets at each destination, even when the same orbit occurs several
times in the triangulation.
-/

namespace GlobalOptimality.Repairs
open FinalDensity Finset Real
open scoped Classical
noncomputable section

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {S : Type} [Fintype S]

structure Marks (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (G : Grants A C.classes.r)
    (S : Type) [Fintype S] where
  face : S → P.Face
  index : S → Fin A.orbitCount
  offset : S → Period
  sites : S → Period → Finset Site
  allowed : ∀ j, A.radius (index j) = C.classes.s ∨ A.radius (index j) = C.classes.r
  unique : ∀ j k, face j = face k → index j = index k → offset j = offset k → j = k
  inside : ∀ j z, ∀ y ∈ sites j z, grid y.1 y.2 ∈ P.region (face j,z)
  small : ∀ j z, A.radius (index j) = C.classes.s →
    sites j z ⊆ A.assignedSites (index j) (z+offset j)
  middle : ∀ j z, A.radius (index j) = C.classes.r →
    sites j z ⊆ G.reserved ⟨index j,(z+offset j).1,(z+offset j).2⟩ \
      A.assignedSites (index j) (z+offset j)

namespace Marks

variable {G : Grants A C.classes.r} (M : Marks C P G S)

def target (i : Fin A.orbitCount) (z : Period) : Finset Site :=
  if A.radius i = C.classes.s then A.assignedSites i z
  else G.reserved ⟨i,z.1,z.2⟩ \ A.assignedSites i z

def atDisc (i : Fin A.orbitCount) (z : Period) (j : S) : Finset Site :=
  if M.index j = i then M.sites j (z-M.offset j) else ∅

private theorem mem_atDisc {i : Fin A.orbitCount} {z : Period} {j : S} {y : Site} :
    y ∈ M.atDisc i z j ↔ M.index j = i ∧ y ∈ M.sites j (z-M.offset j) := by
  by_cases h : M.index j = i <;> simp [atDisc,h]

theorem disjoint (i : Fin A.orbitCount) (z : Period) :
    (Set.univ : Set S).PairwiseDisjoint (M.atDisc i z) := by
  intro j _ k _ hne
  rw [Function.onFun,disjoint_left]
  intro y hy hy'
  obtain ⟨hi,hy⟩ : M.index j = i ∧ y ∈ M.sites j (z-M.offset j) := by
    exact (M.mem_atDisc).mp hy
  obtain ⟨hi',hy'⟩ : M.index k = i ∧ y ∈ M.sites k (z-M.offset k) := by
    exact (M.mem_atDisc).mp hy'
  have hd : (M.face j,z-M.offset j) ≠ (M.face k,z-M.offset k) := by
    intro h
    exact hne (M.unique j k (congrArg Prod.fst h) (hi.trans hi'.symm)
      (sub_right_inj.mp (congrArg Prod.snd h)))
  exact Set.disjoint_left.mp (P.region_disjoint hd) (M.inside _ _ _ hy) (M.inside _ _ _ hy')

theorem count (i : Fin A.orbitCount) (z : Period) :
    (∑ j, if M.index j = i then ((M.sites j (z-M.offset j)).card : ℝ) else 0) ≤
      (target (G := G) i z).card := by
  have hd : ((univ : Finset S) : Set S).PairwiseDisjoint (M.atDisc i z) := by
    simpa using M.disjoint i z
  have hsub : univ.biUnion (M.atDisc i z) ⊆ target (G := G) i z := by
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    obtain ⟨hi,hm⟩ : M.index j = i ∧ y ∈ M.sites j (z-M.offset j) := by
      exact (M.mem_atDisc).mp hj
    rcases M.allowed j with h | h
    · have hs := M.small j (z-M.offset j) h hm
      rw [sub_add_cancel,hi] at hs
      simpa [target,hi ▸ h] using hs
    · have hr := M.middle j (z-M.offset j) h hm
      rw [sub_add_cancel,hi] at hr
      simpa [target,(hi ▸ h : A.radius i = C.classes.r).trans_ne C.classes.hsr.ne.symm] using hr
  have h := card_le_card hsub
  rw [card_biUnion hd] at h
  have h' : (∑ j, ((M.atDisc i z j).card:ℝ)) ≤ (target (G := G) i z).card := by exact_mod_cast h
  simpa [atDisc,apply_ite] using h'


def amount (w : Rate) (j : S) (z : Period) : ℝ :=
  if A.radius (M.index j) = C.classes.s then
    (w.β + if (A.assignedSites (M.index j) (z+M.offset j)).card ≤ 1 then 1 else 0) *
      (M.sites j z).card
  else w.g * (M.sites j z).card

theorem amount_nonneg (w : Rate) (j : S) (z : Period) : 0 ≤ M.amount w j z := by
  have h := w.nonneg
  have hg := w.g_pos
  unfold amount
  split_ifs <;> positivity

def cost (w : Rate) (j : S) (z : Period) : ℝ := M.amount w j z / w.g

private theorem small_bound (hs : C.classes.s < 1/√2) (w : Rate)
    (i : Fin A.orbitCount) (z : Period) (hi : A.radius i = C.classes.s) :
    (∑ j, if M.index j = i then M.cost w j (z-M.offset j) else 0) ≤
      2/w.g - (A.assignedSites i z).card := by
  let n := (A.assignedSites i z).card
  have hn : n ≤ 2 := by
    have hc : A.assignedSites i z ⊆ discSiteFinset (A.orbitPosition i z) C.classes.s := by
      intro y hy
      exact hi ▸ (mem_filter.mp hy).1
    exact (card_le_card hc).trans (by exact_mod_cast SiteCap.two hs (A.orbitPosition i z))
  have hcount := M.count i z
  rw [target,ite_eq_left hi] at hcount
  let c : ℝ := w.β + if n ≤ 1 then 1 else 0
  have hc : 0 ≤ c := by unfold c; have := w.nonneg; split <;> positivity
  have h₁ : (∑ j, if M.index j = i then M.cost w j (z-M.offset j) else 0) =
      c*(∑ j, if M.index j = i then ((M.sites j (z-M.offset j)).card:ℝ) else 0) /w.g := by
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro j _
    by_cases he : M.index j = i
    · simp [cost,amount,he,hi,c,n]
    · simp [he]
  rw [h₁]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hc) w.g_pos.le).trans
  have hg := w.g_pos
  rw [div_sub' hg.ne',div_le_div_iff_of_pos_right hg]
  change c*n ≤ 2 - w.g*n
  unfold c Rate.g
  interval_cases n <;> norm_num <;> linarith

private theorem middle_bound (w : Rate) (i : Fin A.orbitCount) (z : Period)
    (hi : A.radius i = C.classes.r) :
    (∑ j, if M.index j = i then M.cost w j (z-M.offset j) else 0) ≤
      (G.reserved ⟨i,z.1,z.2⟩).card - (A.assignedSites i z).card := by
  have hcount := M.count i z
  rw [target,ite_eq_right (hi.trans_ne C.classes.hsr.ne.symm),
    card_sdiff_of_subset (G.reserved_assigned i z hi),
    Nat.cast_sub (card_le_card (G.reserved_assigned i z hi))] at hcount
  apply le_trans _ hcount
  apply sum_le_sum
  intro j _
  by_cases he : M.index j = i
  · simp [cost,amount,he,hi,C.classes.hsr.ne.symm,mul_div_cancel_left₀ _ w.g_pos.ne']
  · simp [he]


private theorem bound (hs : C.classes.s < 1/√2) (w : Rate) (j : S) : ∃ B, ∀ z, |M.cost w j z| ≤ B := by
  let N := π*(1.02*C.classes.r+√(1/2))^2
  have hN : 0 ≤ N := by unfold N; positivity
  have hg := w.g_pos
  have hβ := w.nonneg
  refine ⟨(w.β+1)*2/w.g+N, fun z => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ M.cost w j z from div_nonneg (M.amount_nonneg w j z) hg.le)]
  rcases M.allowed j with h | h
  · have hc : ((M.sites j z).card : ℝ) ≤ 2 := by
      have hsub : M.sites j z ⊆ discSiteFinset (A.orbitPosition (M.index j) (z+M.offset j)) C.classes.s := by
        intro y hy
        have he := (mem_filter.mp (M.small j z h hy)).1
        rw [h] at he
        exact he
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        (SiteCap.two hs _)
    apply le_add_of_le_of_nonneg _ hN
    unfold cost amount
    rw [ite_eq_left h]
    apply div_le_div_of_nonneg_right _ hg.le
    apply mul_le_mul _ hc (by positivity) (by positivity)
    split <;> linarith
  · have hsub : M.sites j z ⊆ discSiteFinset (A.orbitPosition (M.index j) (z+M.offset j)) (1.02*C.classes.r) := by
      intro y hy
      have he := (mem_sdiff.mp (M.middle j z h hy)).1
      rw [mem_discSiteFinset,A.orbitPosition_address,dist_comm]
      exact G.outer _ y (mem_filter.mp he).1
    have hc : ((M.sites j z).card:ℝ) ≤ N :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans
        (discSiteFinset_card_le_tile_area _ (by have := G.pos; positivity))
    apply le_add_of_nonneg_of_le (by positivity) _
    unfold cost amount
    rw [ite_eq_right (h.trans_ne C.classes.hsr.ne.symm),mul_div_cancel_left₀ _ hg.ne']
    exact hc

def slots (hs : C.classes.s < 1/√2) (w : Rate) : TrappedLosses A P.Face S C.classes.s G where
  face := M.face
  index := M.index
  offset := M.offset
  cost := M.cost w
  bound := M.bound hs w
  allowed := M.allowed
  capacity := by
    intro i z hi
    apply (M.small_bound hs w i z hi).trans
    have h : 2/w.g ≤ 4 := by
      rw [div_le_iff₀ w.g_pos]
      unfold Rate.g
      linarith [w.upper]
    linarith
  reserved := M.middle_bound w

end Marks


/-- Each missed site is marked at its small owner. An extra credited
partner in the footprint union may also use a middle reservation. -/
structure MarkedRow (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (S : Type) [Fintype S] where
  w : Rate
  G : Grants A C.classes.r
  M : Marks C P G S
  transfer : Transfers (C.relevant ⊕ X)
  interior : ∀ f : P.Face, ∀ z, middleFace C f →
    corners C w G f z + (∑ i, transfer.charge (f,i) z) - w.g*overlaps C G f z ≤
      2*w.p*P.faceArea f + 2*(∑ j, if M.face j = f then M.amount w j z else 0)
  mixed : ∀ f : P.Face, ∀ z, ¬ middleFace C f →
    corners C w G f z + (∑ i, transfer.charge (f,i) z) ≤ 2*w.p*P.faceArea f

def MarkedRow.weighted (L : MarkedRow C P S) (hs : C.classes.s < 1/√2) : WeightedRow C P S where
  w := L.w
  G := L.G
  slots := L.M.slots hs L.w
  small := L.M.small_bound hs L.w
  transfer := L.transfer
  interior := by
    intro f z h
    apply (L.interior f z h).trans
    have hg := L.w.g_pos
    rw [mul_assoc 2 L.w.g]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases h' : L.M.face j = f
    · simp [Marks.slots,Marks.cost,h',mul_div_cancel₀ _ hg.ne']
    · simp [Marks.slots,h']
  mixed := L.mixed
  nonneg := fun j z => div_nonneg (L.M.amount_nonneg L.w j z) L.w.g_pos.le

def MarkedChecks : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), C.classes.s < 1/√2 →
    581/64 < C.classes.r^2 → C.classes.r^2 < 100 → ¬ Direct C →
    ∀ (X : Finset ℂ) (P : SupportedPacking A (C.relevant ⊕ X)), P.b = 0.885*C.classes.r →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius (0.885*C.classes.r) i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = 0.885*C.classes.r) →
      ∃ (S : Type) (_ : Fintype S), Nonempty (MarkedRow C P S)

theorem MarkedChecks.weighted (h : MarkedChecks) : WeightedChecks := by
  intro A C hs hr hr' hd X P hb hi hf
  obtain ⟨S,iS,⟨L⟩⟩ := h A C hs hr hr' hd X P hb hi hf
  exact ⟨S,iS,⟨L.weighted hs⟩⟩

end
end GlobalOptimality.Repairs
