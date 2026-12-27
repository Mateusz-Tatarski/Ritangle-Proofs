module

public import Ritangle2020.TreeIntervals
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Directed gaps on the frame between the leaves of a tree. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)
    (U : R.forest.ConnectedComponent)

abbrev Param := ↥(R.leafParams U)

def gap_end (s t : R.Param U) : ℝ := if s < t then t.val else t.val+4

/-- Indices of the elementary wall intervals in a directed gap. -/
def gap (s t : R.Param U) : Finset (R.Param U) := by
  let _ := (R.leafParams_finite U).fintype
  exact Finset.univ.filter fun u => if s < t then s ≤ u ∧ u < t else s ≤ u ∨ u < t

theorem gap_mem (s t u : R.Param U) :
    u ∈ R.gap U s t ↔ if s < t then s ≤ u ∧ u < t else s ≤ u ∨ u < t := by
  simp [gap]

theorem gap_bounds (s t : R.Param U) (hne : s ≠ t) :
    s.val < R.gap_end U s t ∧ R.gap_end U s t < s.val+4 := by
  have hs := R.leafParams_subset U s.property
  have ht := R.leafParams_subset U t.property
  unfold gap_end
  split
  · next h => exact ⟨h,by linarith [hs.1,ht.2]⟩
  · next h =>
    have h' : t.val < s.val := lt_of_le_of_ne (le_of_not_gt h) (fun e => hne (Subtype.ext e.symm))
    exact ⟨by linarith [hs.2,ht.1],by linarith⟩

theorem gap_interval (s t : R.Param U) {u : R.Param U} (hu : u ∈ R.gap U s t) :
    (R.wallInterval U u).core ⊆ frame a '' Ioo s.val (R.gap_end U s t) := by
  rw [R.wallInterval_core]
  rintro _ ⟨x,hx,rfl⟩
  rw [R.gap_mem] at hu
  have hnext := R.nextParam_spec U u.property
  unfold gap_end
  split_ifs at hu ⊢
  · exact ⟨x,⟨lt_of_le_of_lt hu.1 hx.1,hx.2.trans_le
      (hnext.2.2 t.val (Or.inl t.property) hu.2)⟩,rfl⟩
  · rcases hu with h|h
    · have ht := R.leafParams_subset U t.property
      have hu' := R.leafParams_subset U u.property
      exact ⟨x,⟨lt_of_le_of_lt h hx.1,hx.2.trans_le
        (hnext.2.2 (t.val+4) (Or.inr ⟨_,t.property,rfl⟩) (by linarith [ht.1,hu'.2]))⟩,rfl⟩
    · have h' := hnext.2.2 t.val (Or.inl t.property) h
      have hs := R.leafParams_subset U s.property
      have ht := R.leafParams_subset U t.property
      have hu' := R.leafParams_subset U u.property
      exact ⟨x+4,⟨by linarith [hs.2,hu'.1,hx.1],by linarith [hx.2]⟩,
        frame_period _ ⟨by linarith [hu'.1,hx.1],by linarith [hx.2,ht.2]⟩⟩

theorem gap_area (hwall : R.WallContact) (s t : R.Param U) (hne : s ≠ t)
    {S E : Set Plane} (hS : S ⊆ R.treeGraph U) (hE : E ∈ innerFaces a S)
    (hJ : frame a '' Ioo s.val (R.gap_end U s t) ⊆ frontier E) :
    ENNReal.ofReal ((R.gap U s t).card * (a/4)) ≤ volume E := by
  have _ := R.gap_bounds U s t hne
  exact R.interval_area U hwall _ hS hE (fun _ hu => (R.gap_interval U s t hu).trans hJ)

theorem leaf_order (hwall : R.WallContact) :
    ∃ f : Fin (R.treeLeaves U).ncard ≃ R.Param U, StrictMono (fun i => (f i).val) := by
  let _ := (R.leafParams_finite U).fintype
  have h : Fintype.card (R.Param U) = (R.treeLeaves U).ncard := by
    rw [Set.fintypeCard_eq_ncard,R.leafParams_card U hwall]
  let f := Fintype.orderIsoFinOfCardEq (R.Param U) h
  exact ⟨f.toEquiv,fun _ _ h => f.strictMono h⟩

theorem gap_count {n : ℕ} (f : Fin n ≃ R.Param U) (hf : StrictMono (fun i => (f i).val))
    (i j : Fin n) :
    (R.gap U (f i) (f j)).card = if i < j then j.val-i.val else n-i.val+j.val := by
  have hlt (x y : Fin n) : f x < f y ↔ x < y := hf.lt_iff_lt
  have hle (x y : Fin n) : f x ≤ f y ↔ x ≤ y := hf.le_iff_le
  have eq : R.gap U (f i) (f j) =
      (if i < j then Finset.Ico i j else Finset.Ici i ∪ Finset.Iio j).image f := by
    ext x
    obtain ⟨k,rfl⟩ := f.surjective x
    simp only [R.gap_mem,hlt,hle]
    simp only [Finset.mem_image,f.injective.eq_iff,exists_eq_right]
    split <;> simp
  rw [eq,Finset.card_image_of_injective _ f.injective]
  split
  · exact Fin.card_Ico i j
  · next h =>
    have hd : Disjoint (Finset.Ici i) (Finset.Iio j) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact h ((Finset.mem_Ici.mp hx).trans_lt (Finset.mem_Iio.mp hx'))
    rw [Finset.card_union_of_disjoint hd,Fin.card_Ici,Fin.card_Iio]


/-- Branching vertices belonging to this particular tree. -/
def treeBranches : Set R.InteriorVertex := {x ∈ R.branches | Sum.inl x ∈ U.supp}

theorem tree_balance (hwall : R.WallContact) :
    (R.treeLeaves U).ncard =
      2 + ∑ x ∈ (toFinite (R.treeBranches U)).toFinset, (R.degree x.val - 2) := by
  let _ := Fintype.ofFinite R.Vertex
  let S := (toFinite U.supp).toFinset
  let K := (toFinite (R.treeBranches U)).toFinset
  have hs := U.toSimpleGraph.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hs
  have hn := ((R.forest_acyclic hwall).isTree_connectedComponent U).ncard_edgeSet_add_one
  have hdeg (x : U) : U.toSimpleGraph.degree x = (R.forest.neighborSet x.val).ncard := by
    have hsub : R.forest.neighborSet x.val ⊆ U.supp := fun _ h =>
      (U.mem_supp_congr_adj h).mp x.property
    have h := SimpleGraph.degree_induce_of_neighborSet_subset (v := x) hsub
    change U.toSimpleGraph.degree x = R.forest.degree x.val at h
    rw [h,SimpleGraph.ncard_neighborSet]
  simp_rw [hdeg] at hs
  have hs' : ∑ x ∈ S, (R.forest.neighborSet x).ncard = 2 * U.toSimpleGraph.edgeSet.ncard := by
    exact (Finset.sum_subtype S (fun _ => (toFinite U.supp).mem_toFinset)
      (fun x => (R.forest.neighborSet x).ncard)).trans hs
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at hs'
  simp_rw [R.interior_valence hwall,R.leaf_valence,Finset.sum_const,smul_eq_mul,mul_one] at hs'
  have hS : S.card = Nat.card U := (ncard_eq_toFinset_card U.supp (toFinite _)).symm.trans U.ncard_supp
  have hL : S.toRight.card = (R.treeLeaves U).ncard := by
    rw [ncard_eq_toFinset_card _ (toFinite _)]
    congr 1
    ext x
    simp [S,treeLeaves]
  have hV := S.card_toLeft_add_card_toRight
  have hsub : K ⊆ S.toLeft := by
    intro x hx
    rw [Finset.mem_toLeft]
    exact (toFinite U.supp).mem_toFinset.mpr ((toFinite _).mem_toFinset.mp hx).2
  have hdiff : ∑ x ∈ K, (R.degree x.val - 2) = ∑ x ∈ S.toLeft, (R.degree x.val - 2) := by
    apply Finset.sum_subset hsub
    intro x hx hx'
    have h : Sum.inl x ∈ U.supp :=
      (toFinite U.supp).mem_toFinset.mp (Finset.mem_toLeft.mp hx)
    by_contra hn
    exact hx' ((toFinite _).mem_toFinset.mpr ⟨fun e => hn (by rw [e]; rfl),h⟩)
  have hlo : S.toLeft.card * 2 ≤ ∑ x ∈ S.toLeft, R.degree x.val := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ => R.degree_lower x.property
  change (R.treeLeaves U).ncard = 2 + ∑ x ∈ K, (R.degree x.val - 2)
  rw [hdiff,Finset.sum_tsub_distrib _ (fun x _ => R.degree_lower x.property),
    Finset.sum_const,smul_eq_mul]
  omega


/-- The shape of one tree, recording both the leaves and its branches. -/
inductive TreeType : Prop where
  | crosscut (hn : (R.treeLeaves U).ncard = 2) (hb : R.treeBranches U = ∅)
  | tripod (hn : (R.treeLeaves U).ncard = 3) (x : R.InteriorVertex)
      (hb : R.treeBranches U = {x}) (hx : R.degree x.val = 3)
  | four_star (hn : (R.treeLeaves U).ncard = 4) (x : R.InteriorVertex)
      (hb : R.treeBranches U = {x}) (hx : R.degree x.val = 4)
  | double_tripod (hn : (R.treeLeaves U).ncard = 4) (x y : R.InteriorVertex)
      (hne : x ≠ y) (hb : R.treeBranches U = {x,y})
      (hx : R.degree x.val = 3) (hy : R.degree y.val = 3)

theorem tree_type (hwall : R.WallContact) : R.TreeType U := by
  have h := R.tree_balance U hwall
  have hsub : R.treeBranches U ⊆ R.branches := fun _ h => h.1
  have hn := (ncard_le_ncard hsub).trans (R.branch_bound hwall)
  have h₁ (x : R.InteriorVertex) (hx : x ∈ R.treeBranches U) : 3 ≤ R.degree x.val := by
    have h := R.degree_lower x.property
    have h' : R.degree x.val ≠ 2 := hx.1
    omega
  have h₂ (x : R.InteriorVertex) (hx : x ∈ R.treeBranches U) : R.degree x.val ≤ 4 := by
    have h := R.forest_balance hwall
    have hp := R.forest_component_pos hwall
    have h' := Finset.single_le_sum (f := fun y => R.degree y - 2)
      (fun _ _ => Nat.zero_le _) ((R.vertices_finite.inter_of_left _).mem_toFinset.mpr x.property)
    omega
  have h₃ : (∑ x ∈ (toFinite (R.treeBranches U)).toFinset, (R.degree x.val - 2)) ≤ 2 := by
    let _ := Fintype.ofFinite R.InteriorVertex
    have hsum := R.forest_balance hwall
    have hp := R.forest_component_pos hwall
    have he := Finset.sum_subtype (F := inferInstanceAs (Fintype R.InteriorVertex))
      _ (fun _ => (R.vertices_finite.inter_of_left (interior (rectangle a))).mem_toFinset)
      (fun y => R.degree y - 2)
    rw [he] at hsum
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : R.InteriorVertex => R.degree x.val - 2)
      (Finset.subset_univ (toFinite (R.treeBranches U)).toFinset) (fun _ _ _ => Nat.zero_le _)
    have hbound : (∑ x : R.InteriorVertex, (R.degree x.val - 2)) ≤ 2 := by
      change (∑ x : R.InteriorVertex, (R.degree x.val - 2)) + Nat.card R.forest.ConnectedComponent = 3 at hsum
      omega
    exact hle.trans hbound
  by_cases he : R.treeBranches U = ∅
  · simp [he] at h
    exact .crosscut h he
  by_cases hcount : (R.treeBranches U).ncard = 1
  · obtain ⟨x,hx⟩ := ncard_eq_one.mp hcount
    have hm := h₁ x (hx.symm ▸ mem_singleton x)
    have hm' := h₂ x (hx.symm ▸ mem_singleton x)
    simp [hx] at h
    by_cases e : R.degree x.val = 3
    · exact .tripod (by omega) x hx e
    · exact .four_star (by omega) x hx (by omega)
  have hcount' : (R.treeBranches U).ncard = 2 := by
    have hpos := (ncard_pos (toFinite _)).mpr (Set.ne_empty_iff_nonempty.mp he)
    omega
  obtain ⟨x,y,hne,hxy⟩ := ncard_eq_two.mp hcount'
  have hx := h₁ x (hxy.symm ▸ Or.inl rfl)
  have hy := h₁ y (hxy.symm ▸ Or.inr rfl)
  simp [hxy,hne] at h h₃
  exact .double_tripod (by omega) x y hne hxy (by omega) (by omega)

end
end Ritangle2020.ReducedGraph
