module

public import Ritangle2020.BaseFaces
public import Ritangle2020.FaceGrowth
public import Ritangle2020.JoinLift

@[expose] public section

/-! Exact edge count. Track the inner faces and the components
represented by the marked vertices. -/
namespace Ritangle2020
open Set Excursions

variable {a : ℝ} {V H G : Set Plane}

theorem unaffected_component (A : Arc)
    (hpc : ∀ x ∈ H, IsClosed (pathComponentIn H x) ∧ IsClosed (H \ pathComponentIn H x))
    (hd : Disjoint A.core H) {x : Plane} (hx : x ∈ H)
    (hl : ¬JoinedIn H x (A.γ A.l)) (hr : ¬JoinedIn H x (A.γ A.r)) :
    pathComponentIn (H ∪ A.trace) x = pathComponentIn H x := by
  let C := pathComponentIn H x
  let D := (H \ C) ∪ A.trace
  have hc : IsClosed C := (hpc x hx).1
  have hd' : IsClosed D := (hpc x hx).2.union A.compact.isClosed
  have hdis : Disjoint C D := by
    rw [disjoint_left]
    rintro y hy (hy'|hy')
    · exact hy'.2 hy
    rw [A.trace_eq] at hy'
    rcases hy' with h|h|h
    · exact disjoint_left.mp hd h (pathComponentIn_subset hy)
    · exact hl (h ▸ hy)
    · exact hr (h ▸ hy)
  have hs : H ∪ A.trace ⊆ C ∪ D := by
    rintro y (hy|hy)
    · by_cases h : y ∈ C
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hy,h⟩)
    · exact Or.inr (Or.inr hy)
  have hp := (isPathConnected_pathComponentIn (show x ∈ H ∪ A.trace from Or.inl hx)).isConnected.isPreconnected
  refine Subset.antisymm ?_ (pathComponentIn_mono subset_union_left)
  intro y hy
  by_contra h
  obtain ⟨z,hz,hz'⟩ := hp Dᶜ Cᶜ hd'.isOpen_compl hc.isOpen_compl
    (fun z hz => (hs (pathComponentIn_subset hz)).imp (fun h => disjoint_left.mp hdis h)
      (fun h g => disjoint_left.mp hdis g h))
    ⟨x,mem_pathComponentIn_self (Or.inl hx),disjoint_left.mp hdis (mem_pathComponentIn_self hx)⟩
    ⟨y,hy,h⟩
  exact (hs (pathComponentIn_subset hz)).elim hz'.2 hz'.1

open scoped Classical in
theorem pathCount_step (hv : V.Finite) (hV : V ⊆ H) (A : Arc)
    (hends : A.ends ⊆ V) (hd : Disjoint A.core H)
    (hpc : ∀ x ∈ H, IsClosed (pathComponentIn H x) ∧ IsClosed (H \ pathComponentIn H x)) :
    pathCount V (H ∪ A.trace) + (if JoinedIn H (A.γ A.l) (A.γ A.r) then 0 else 1) =
      pathCount V H := by
  classical
  let S := range (fun v : V => pathComponentIn H v.val)
  let S' := range (fun v : V => pathComponentIn (H ∪ A.trace) v.val)
  let L := pathComponentIn H (A.γ A.l)
  let R := pathComponentIn H (A.γ A.r)
  have hL : L ∈ S := ⟨⟨_,hends (Or.inl rfl)⟩,rfl⟩
  have hR : R ∈ S := ⟨⟨_,hends (Or.inr rfl)⟩,rfl⟩
  let := hv.fintype
  have hS : S.Finite := finite_range _
  let T := S \ {L,R}
  have hT : T ⊆ S' := by
    rintro _ ⟨⟨v,rfl⟩,hn⟩
    have h₁ : ¬JoinedIn H v.val (A.γ A.l) := fun h =>
      hn (Or.inl (pathComponentIn_congr h).symm)
    have h₂ : ¬JoinedIn H v.val (A.γ A.r) := fun h =>
      hn (Or.inr (pathComponentIn_congr h).symm)
    exact ⟨v,unaffected_component A hpc hd (hV v.property) h₁ h₂⟩
  let P := pathComponentIn (H ∪ A.trace) (A.γ A.l)
  have hP : P ∈ S' := ⟨⟨_,hends (Or.inl rfl)⟩,rfl⟩
  have hP' : P ∉ T := by
    rintro ⟨⟨v,hv'⟩,hn⟩
    have h : A.γ A.l ∈ pathComponentIn H v.val := by
      rw [show pathComponentIn H v.val = P from hv']
      exact mem_pathComponentIn_self (Or.inl (hV (hends (Or.inl rfl))))
    exact hn (Or.inl (hv'.symm.trans (pathComponentIn_congr h).symm))
  have hlow := ncard_le_ncard (show insert P T ⊆ S' from insert_subset hP hT) (finite_range _)
  rw [ncard_insert_of_notMem hP' hS.sdiff] at hlow
  have hm := pathCount_mono hv hV (subset_union_left : H ⊆ H ∪ A.trace)
  have hcount := ncard_sdiff_add_ncard (s := S) (t := {L,R}) hS ((finite_singleton _).insert _) 
  rw [union_eq_self_of_subset_right (insert_subset hL (singleton_subset_iff.mpr hR))] at hcount
  change T.ncard + _ = S.ncard at hcount
  change S'.ncard ≤ S.ncard at hm
  split
  · next h =>
    have eq : L = R := (pathComponentIn_congr h).symm
    rw [eq,insert_eq_of_mem (mem_singleton R),ncard_singleton] at hcount
    change S'.ncard + 0 = S.ncard
    omega
  · next h =>
    have hn : L ≠ R := by
      intro e
      apply h
      change A.γ A.r ∈ L
      rw [e]
      exact mem_pathComponentIn_self (hV (hends (Or.inr rfl)))
    rw [ncard_pair_eq_two_iff.mpr hn] at hcount
    have hj : JoinedIn (H ∪ A.trace) (A.γ A.l) (A.γ A.r) :=
      (A.pathConnected.joinedIn _ ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩ _
        ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩).mono subset_union_right
    have hstrict := pathCount_strict hv hV subset_union_left (hends (Or.inl rfl))
      (hends (Or.inr rfl)) h hj
    change S'.ncard < S.ncard at hstrict
    change S'.ncard + 1 = S.ncard
    omega

/-- The equation holds for every intermediate graph in the insertion
order, starting with all vertices and the walls. -/
theorem Dissection.euler_count (D : Dissection a) (hv : V.Finite)
    (hvs : V ⊆ D.supportSet) (hwall : (V ∩ frontier (rectangle a)).Nonempty)
    (t : Finset Arc) (hs : ∀ i ∈ t, i.trace ⊆ D.supportSet)
    (he : ∀ i ∈ t, i.ends ⊆ V)
    (hd : ∀ i ∈ t, Disjoint i.core (frontier (rectangle a) ∪ V))
    (hint : ∀ i ∈ t, i.core ⊆ interior (rectangle a))
    (hp : (t : Set Arc).Pairwise (fun i j => Disjoint i.core j.core)) :
    let H := (frontier (rectangle a) ∪ V) ∪ ⋃ i ∈ t, i.trace
    t.card + pathCount V H = (innerFaces a H).ncard + (V ∩ interior (rectangle a)).ncard := by
  classical
  let W := frontier (rectangle a) ∪ V
  have hW : IsClosed W := isClosed_frontier.union hv.isClosed
  have hW' : W ⊆ D.supportSet := union_subset subset_union_right hvs
  have hrect : V ⊆ rectangle a :=
    hvs.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  let H := fun s : Finset Arc => W ∪ ⋃ i ∈ s, i.trace
  have hH (s : Finset Arc) : IsClosed (H s) :=
    hW.union (s.finite_toSet.isClosed_biUnion fun i _ => i.compact.isClosed)
  have hpc (s : Finset Arc) : ∀ x ∈ H s, IsClosed (pathComponentIn (H s) x) ∧
      IsClosed (H s \ pathComponentIn (H s) x) := by
    let := hv.fintype
    obtain ⟨B,_,hb⟩ := wall_cycle D.width
    let F : Option (V ⊕ ↥s) → Set Plane
      | none => B.trace
      | some (.inl v) => {v.val}
      | some (.inr i) => i.val.trace
    have heq : H s = ⋃ i, F i := by
      rw [show H s = (B.trace ∪ V) ∪ ⋃ i ∈ s, i.trace by simp [H,W,hb]]
      ext x
      constructor
      · rintro ((hx|hx)|hx)
        · exact mem_iUnion.mpr ⟨none,hx⟩
        · exact mem_iUnion.mpr ⟨some (.inl ⟨x,hx⟩),rfl⟩
        · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨some (.inr ⟨i,hi⟩),hx⟩
      · intro hx
        obtain ⟨i,hx⟩ := mem_iUnion.mp hx
        match i with
        | none => exact Or.inl (Or.inl hx)
        | some (.inl v) => exact Or.inl (Or.inr (show x ∈ V from (show x = v.val from hx) ▸ v.property))
        | some (.inr i) => exact Or.inr (mem_iUnion₂.mpr ⟨i.val,i.property,hx⟩)
    rw [heq]
    apply closed_path_components F
    · rintro (_|v|i)
      · exact B.compact
      · exact isCompact_singleton
      · exact i.val.compact
    · rintro (_|v|i)
      · exact B.pathConnected
      · exact isPathConnected_singleton v.val
      · exact i.val.pathConnected
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Finset.notMem_empty,iUnion_false,iUnion_empty,union_empty,zero_add]
    rw [vertex_count_start_eq D.width hv hrect hwall,D.base_faces hv hvs,add_comm]
  | @insert i t hi ih =>
    have hs' : H t ⊆ D.supportSet := union_subset hW' (iUnion₂_subset fun j hj =>
      hs j (Finset.mem_insert_of_mem hj))
    have hsub : H t ⊆ H t ∪ i.trace := subset_union_left
    have ht := Finset.subset_insert i t
    have ih' := ih (fun j hj => hs j (ht hj)) (fun j hj => he j (ht hj))
      (fun j hj => hd j (ht hj)) (fun j hj => hint j (ht hj)) (hp.mono ht)
    have heq : H (insert i t) = H t ∪ i.trace := by
      simp only [H,Finset.set_biUnion_insert]
      rw [union_comm i.trace, ← union_assoc]
    change (insert i t).card + pathCount V (H (insert i t)) =
      (innerFaces a (H (insert i t))).ncard + _
    rw [heq,Finset.card_insert_of_notMem hi]
    have hsi := hs i (Finset.mem_insert_self i t)
    have hen := he i (Finset.mem_insert_self i t)
    have hcl : IsClosed (H t ∪ i.trace) := (hH t).union i.compact.isClosed
    have hss : H t ∪ i.trace ⊆ D.supportSet := union_subset hs' hsi
    have hV : V ⊆ H t := subset_union_right.trans subset_union_left
    have hw : frontier (rectangle a) ⊆ H t := subset_union_left.trans subset_union_left
    have hdis : Disjoint i.core (H t) := by
      rw [disjoint_left]
      rintro x hx (hw|hw)
      · exact disjoint_left.mp (hd i (Finset.mem_insert_self i t)) hx hw
      obtain ⟨j,hj',hxj⟩ := mem_iUnion₂.mp hw
      rw [Arc.trace_eq] at hxj
      rcases hxj with hc'|he'
      · exact disjoint_left.mp (hp (Finset.mem_insert_self i t) (ht hj')
          (show i ≠ j by rintro rfl; contradiction)) hx hc'
      · exact disjoint_left.mp (hd i (Finset.mem_insert_self i t)) hx
          (Or.inr (he j (ht hj') he'))
    have hcount := pathCount_step hv hV i hen hdis (hpc t)
    change t.card + pathCount V (H t) = (innerFaces a (H t)).ncard + _ at ih'
    by_cases hj : JoinedIn (H t) (i.γ i.l) (i.γ i.r)
    · rw [ite_eq_left hj] at hcount
      obtain ⟨x,y,hx,hy,hxy,hxy'⟩ := excursion_separation D (H t) i (hH t)
        hw hs' hsi hdis hj
      have hstrict := D.innerFaces_strict hsub hss (hH t) hcl hx hy hxy hxy'
      have hmax := D.innerFaces_growth (hH t) hw i (hen.trans hV) hdis
        (hint i (Finset.mem_insert_self i t)) hss
      omega
    · rw [ite_eq_right hj] at hcount
      have hsame := D.join_no_split i (hH t) hw hss (hen.trans hV) hdis hj (hpc t)
      omega

end Ritangle2020
