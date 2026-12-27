module

public import Ritangle2020.Reduction
public import Ritangle2020.ClassCount

@[expose] public section

/-! A one-sided Euler bound obtained by adding the interior edges to
the walls and the finite set of vertices. Each insertion either joins
two path components or separates two previously equivalent marks. -/
namespace Ritangle2020
open Set Excursions

variable {a : ℝ} {V G : Set Plane}

theorem vertex_count_start (ha : 1 ≤ a) (hv : V.Finite)
    (hrect : V ⊆ rectangle a) :
    pathCount V (frontier (rectangle a) ∪ V) ≤ (V ∩ interior (rectangle a)).ncard + 1 := by
  classical
  let W := frontier (rectangle a)
  let H := W ∪ V
  let f := pathComponentIn H
  obtain ⟨B,_,he⟩ := wall_cycle ha
  have hw : IsPathConnected W := by unfold W; rw [← he]; exact B.pathConnected
  obtain ⟨x,hx⟩ := hw.nonempty
  have hsub : range (fun v : V => f v.val) ⊆
      f '' (V ∩ interior (rectangle a)) ∪ {f x} := by
    rintro _ ⟨v,rfl⟩
    by_cases h : v.val ∈ interior (rectangle a)
    · exact Or.inl ⟨v.val,⟨v.property,h⟩,rfl⟩
    have ht : v.val ∈ W := ⟨subset_closure (hrect v.property),h⟩
    have hj := (hw.joinedIn x hx v.val ht).mono (subset_union_left : W ⊆ H)
    exact Or.inr (pathComponentIn_congr hj)
  apply (ncard_le_ncard hsub (((hv.inter_of_left _).image f).union (finite_singleton _))).trans
  exact (ncard_union_le _ _).trans (add_le_add (ncard_image_le (hv.inter_of_left _)) (ncard_singleton _).le)

theorem Dissection.face_count_pos (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hc : IsClosed G) : 0 < (innerFaces a G).ncard := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  rw [D.reduced_faces hs hc (fun i => (hp i).1)]
  exact (ncard_pos (finite_range _)).mpr (range_nonempty _)

/-- The graph can be tracked through an arbitrary order of the edges.
The vertices have already been included, even those not yet incident to
any inserted edge. -/
theorem Dissection.edge_count_partial (D : Dissection a) (hv : V.Finite)
    (hvs : V ⊆ D.supportSet) (t : Finset Arc)
    (hs : ∀ i ∈ t, i.trace ⊆ D.supportSet)
    (he : ∀ i ∈ t, i.ends ⊆ V)
    (hd : ∀ i ∈ t, Disjoint i.core (frontier (rectangle a) ∪ V))
    (hp : (t : Set Arc).Pairwise (fun i j => Disjoint i.core j.core)) :
    let H := (frontier (rectangle a) ∪ V) ∪ ⋃ i ∈ t, i.trace
    t.card + pathCount V H ≤ (innerFaces a H).ncard + (V ∩ interior (rectangle a)).ncard := by
  classical
  let W := frontier (rectangle a) ∪ V
  have hW : IsClosed W := isClosed_frontier.union hv.isClosed
  have hW' : W ⊆ D.supportSet := union_subset subset_union_right hvs
  have hrect : V ⊆ rectangle a :=
    hvs.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  let H := fun s : Finset Arc => W ∪ ⋃ i ∈ s, i.trace
  have hH (s : Finset Arc) : IsClosed (H s) :=
    hW.union (s.finite_toSet.isClosed_biUnion fun i _ => i.compact.isClosed)
  induction t using Finset.induction_on with
  | empty =>
    have h₁ := vertex_count_start D.width hv hrect
    have h₂ := D.face_count_pos hW' hW
    simp only [Finset.card_empty,Finset.notMem_empty, iUnion_false, iUnion_empty,union_empty,zero_add]
    change pathCount V W ≤ _ at h₁
    change pathCount V W ≤ (innerFaces a W).ncard + _
    omega
  | @insert i t hi ih =>
    have hs' : H t ⊆ D.supportSet := union_subset hW' (iUnion₂_subset fun j hj =>
      hs j (Finset.mem_insert_of_mem hj))
    have hsub : H t ⊆ H t ∪ i.trace := subset_union_left
    have ht := Finset.subset_insert i t
    have ih' := ih (fun j hj => hs j (ht hj)) (fun j hj => he j (ht hj))
      (fun j hj => hd j (ht hj)) (hp.mono ht)
    have heq : H (insert i t) = H t ∪ i.trace := by
      simp only [H,Finset.set_biUnion_insert]
      rw [union_comm i.trace, ← union_assoc]
    change (insert i t).card + pathCount V (H (insert i t)) ≤
      (innerFaces a (H (insert i t))).ncard + _
    rw [heq,Finset.card_insert_of_notMem hi]
    have hsi := hs i (Finset.mem_insert_self i t)
    have hen := he i (Finset.mem_insert_self i t)
    have hcl : IsClosed (H t ∪ i.trace) := (hH t).union i.compact.isClosed
    have hss : H t ∪ i.trace ⊆ D.supportSet := union_subset hs' hsi
    have hmono := D.innerFaces_mono hsub hss (hH t) hcl
    have hV : V ⊆ H t := subset_union_right.trans subset_union_left
    have hcount := pathCount_mono hv hV hsub
    change t.card + pathCount V (H t) ≤ (innerFaces a (H t)).ncard + _ at ih'
    by_cases hj : JoinedIn (H t) (i.γ i.l) (i.γ i.r)
    · have hdis : Disjoint i.core (H t) := by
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
      obtain ⟨x,y,hx,hy,hxy,hxy'⟩ := excursion_separation D (H t) i (hH t)
        (subset_union_left.trans subset_union_left) hs' hsi hdis hj
      have hstrict := D.innerFaces_strict hsub hss (hH t) hcl hx hy hxy hxy'
      omega
    · have hjoin : JoinedIn (H t ∪ i.trace) (i.γ i.l) (i.γ i.r) :=
        (i.pathConnected.joinedIn _ ⟨_,left_mem_Icc.mpr i.lt.le,rfl⟩ _
          ⟨_,right_mem_Icc.mpr i.lt.le,rfl⟩).mono subset_union_right
      have hstrict := pathCount_strict hv hV hsub (hen (Or.inl rfl)) (hen (Or.inr rfl)) hj hjoin
      omega


/-- The internal edge count exceeds the interior vertex count by at most three. -/
theorem Dissection.edge_count_upper (D : Dissection a) (hs : G ⊆ D.supportSet)
    (I : Finset Arc) (hsub : ∀ A ∈ I, A.trace ⊆ G)
    (hi : ∀ A ∈ I, A.core ⊆ interior (rectangle a))
    (hd : (I : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace)) :
    let V := ⋃ A ∈ I, A.ends
    I.card ≤ (V ∩ interior (rectangle a)).ncard + 3 := by
  classical
  let V := ⋃ A ∈ I, A.ends
  have hv : V.Finite := I.finite_toSet.biUnion (fun A _ => (finite_singleton _).insert _)
  have hvs : V ⊆ G := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
    exact hsub A hA (A.trace_eq.symm ▸ (Or.inr hx : x ∈ A.core ∪ A.ends))
  have he : ∀ A ∈ I, A.ends ⊆ V := fun A hA _ hx => mem_iUnion₂.mpr ⟨A,hA,hx⟩
  have hdis : ∀ A ∈ I, Disjoint A.core (frontier (rectangle a) ∪ V) := by
    intro A hA
    rw [disjoint_left]
    rintro x hx (hw|hv')
    · exact hw.2 (hi A hA hx)
    obtain ⟨B,hB,hx'⟩ := mem_iUnion₂.mp hv'
    by_cases e : A = B
    · subst B
      obtain ⟨s,hss,rfl⟩ := hx
      rcases hx' with hx'|hx'
      · exact hss.1.ne' (A.inj (Ioo_subset_Ico_self hss) (left_mem_Ico.mpr A.lt) hx')
      · exact A.last s hss hx'
    · exact disjoint_left.mp (hd hA hB e) hx (B.trace_eq.symm ▸ (Or.inr hx' : x ∈ B.core ∪ B.ends))
  let H := (frontier (rectangle a) ∪ V) ∪ ⋃ A ∈ I, A.trace
  have h := D.edge_count_partial hv (hvs.trans hs) I
    (fun A ha => (hsub A ha).trans hs) he hdis (fun _ ha _ hb hn =>
      (hd ha hb hn).mono_right (image_mono Ioo_subset_Icc_self))
  change I.card + pathCount V H ≤ (innerFaces a H).ncard + _ at h
  have hn : (innerFaces a H).ncard ≤ 4 :=
    (D.reduced_faces_card (show H ⊆ D.supportSet from
      union_subset (union_subset subset_union_right (hvs.trans hs))
        (iUnion₂_subset fun A ha => (hsub A ha).trans hs))
      ((isClosed_frontier.union hv.isClosed).union
        (I.finite_toSet.isClosed_biUnion fun A _ => A.compact.isClosed))).2
  by_cases hI : I.Nonempty
  · obtain ⟨A,hA⟩ := hI
    have hv' : V.Nonempty := ⟨_,he A hA (Or.inl rfl)⟩
    let : Finite V := hv
    let : Nonempty V := ⟨⟨hv'.some,hv'.some_mem⟩⟩
    have hp : 0 < pathCount V H :=
      (ncard_pos (finite_range _)).mpr (range_nonempty _)
    change I.card ≤ (V ∩ interior (rectangle a)).ncard + 3
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI,Finset.card_empty]
    exact Nat.zero_le _

end Ritangle2020
