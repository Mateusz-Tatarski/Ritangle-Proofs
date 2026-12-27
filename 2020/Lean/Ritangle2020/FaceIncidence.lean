module

public import Ritangle2020.FaceBoundary
public import Ritangle2020.Cycles
public import Ritangle2020.ArcSeparation

@[expose] public section

/-! The lower bound on the sum of the inner face perimeters. -/
namespace Ritangle2020
open Set Metric MeasureTheory Excursions
open scoped ENNReal
variable {a : ℝ} {G : Set Plane}

namespace Excursions

/-- The two endpoints of a subarc on a cycle can still be joined on the graph
after removing the open subarc. Delete one interior point of the subarc,
then collapse the two halves onto the corresponding endpoints. -/
theorem Arc.return_path (A : Arc) (hA : A.trace ⊆ G)
    (hG : IsClosed (G \ A.core))
    {B : Arc} (he : B.γ B.l = B.γ B.r) (hB : A.trace ⊆ B.trace) (hBG : B.trace ⊆ G) :
    JoinedIn (G \ A.core) (A.γ A.l) (A.γ A.r) := by
  classical
  let t := (A.l + A.r)/2
  have ht : t ∈ Ioo A.l A.r := by unfold t; constructor <;> linarith [A.lt]
  have hleft : A.γ A.l ∈ G \ A.core := by
    refine ⟨hA ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩,?_⟩
    rintro ⟨s,hs,h⟩
    exact hs.1.ne' (A.inj (Ioo_subset_Ico_self hs) (left_mem_Ico.mpr A.lt) h)
  have hright : A.γ A.r ∈ G \ A.core := by
    refine ⟨hA ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩,?_⟩
    rintro ⟨s,hs,h⟩
    exact A.last s hs h
  have hp := (B.loop_delete_path he (A.γ t)).joinedIn (A.γ A.l)
    ⟨hB ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩,fun h => hleft.2 ⟨t,ht,h.symm⟩⟩ (A.γ A.r)
    ⟨hB ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩,fun h => hright.2 ⟨t,ht,h.symm⟩⟩
  let P := range hp.somePath
  have hP : IsClosed P := (isCompact_range hp.somePath.continuous).isClosed
  have hpP : P ⊆ B.trace \ {A.γ t} := range_subset_iff.mpr hp.somePath_mem
  let L := A.γ '' Icc A.l t
  let R := A.γ '' Icc t A.r
  have hL : IsClosed L :=
    (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc le_rfl ht.2.le))).isClosed
  have hR : IsClosed R :=
    (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc ht.1.le le_rfl))).isClosed
  let f := fun x : Plane => if x ∈ A.core then if x ∈ L then A.γ A.l else A.γ A.r else x
  have hfL : ContinuousOn f (P ∩ L) := by
    apply (continuousOn_const (c := A.γ A.l)).congr
    rintro _ ⟨_,s,hs,rfl⟩
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]
      exact ite_eq_right hleft.2
    · unfold f
      rw [ ite_eq_left (show A.γ s ∈ A.core from
        ⟨s,⟨h,hs.2.trans_lt ht.2⟩,rfl⟩), ite_eq_left (show A.γ s ∈ L from ⟨s,hs,rfl⟩)]
  have hfR : ContinuousOn f (P ∩ R) := by
    apply (continuousOn_const (c := A.γ A.r)).congr
    rintro _ ⟨hx,s,hs,rfl⟩
    rcases hs.2.eq_or_lt with h|h
    · rw [h]
      exact ite_eq_right hright.2
    · have hn : A.γ s ∉ L := by
        rintro ⟨u,hu,e⟩
        have eq := A.inj ⟨hu.1,hu.2.trans_lt ht.2⟩ ⟨ht.1.le.trans hs.1,h⟩ e
        exact (hpP hx).2 (congrArg A.γ (le_antisymm (eq ▸ hu.2) hs.1))
      unfold f
      rw [ ite_eq_left (show A.γ s ∈ A.core from
        ⟨s,⟨ht.1.trans_le hs.1,h⟩,rfl⟩),ite_eq_right hn]
  have hfG : ContinuousOn f (P ∩ (G \ A.core)) :=
    continuousOn_id.congr (fun _ hx => ite_eq_right hx.2.2)
  have hf : ContinuousOn f P := by
    refine ((hfL.union_of_isClosed hfR (hP.inter hL) (hP.inter hR)).union_of_isClosed
      hfG ((hP.inter hL).union (hP.inter hR)) (hP.inter hG)).mono ?_
    intro x hx
    by_cases h : x ∈ A.core
    · obtain ⟨s,hs,rfl⟩ := h
      rcases le_total s t with h|h
      · exact Or.inl (Or.inl ⟨hx,s,⟨hs.1.le,h⟩,rfl⟩)
      · exact Or.inl (Or.inr ⟨hx,s,⟨h,hs.2.le⟩,rfl⟩)
    exact Or.inr ⟨hx,hBG (hpP hx).1,h⟩
  have hp' : JoinedIn P (A.γ A.l) (A.γ A.r) := ⟨hp.somePath,fun _ => mem_range_self _⟩
  have h := hp'.map hf
  change JoinedIn _ (f _) (f _) at h
  rw [show f (A.γ A.l) = A.γ A.l from ite_eq_right hleft.2,
    show f (A.γ A.r) = A.γ A.r from ite_eq_right hright.2] at h
  apply h.mono
  rintro _ ⟨x,hx,rfl⟩
  unfold f
  split
  · split
    · exact hleft
    · exact hright
  · exact ⟨hBG (hpP hx).1,by assumption⟩

private theorem face_from_segment {x p : Plane} (hx : x ∈ G)
    (hp : p ∈ interior (rectangle a) \ G)
    (hseg : segment ℝ p x \ {x} ⊆ interior (rectangle a) \ G) :
    x ∈ frontier (connectedComponentIn (interior (rectangle a) \ G) p) := by
  let U := interior (rectangle a) \ G
  let F := connectedComponentIn U p
  have hpre : IsPreconnected (openSegment ℝ p x) := (convex_openSegment p x).isPreconnected
  have hs : openSegment ℝ p x ⊆ U := by
    intro y hy
    refine hseg ⟨openSegment_subset_segment ℝ p x hy,?_⟩
    rw [openSegment_eq_image] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    intro h
    change (1-t) • p + t • x = x at h
    have eq : (1-t) • (p - x) = 0 := by
      rw [smul_sub, sub_smul 1 t x, one_smul]
      exact sub_eq_zero.mpr (eq_sub_of_add_eq h)
    have hp' := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left (sub_pos.mpr ht.2).ne')
    exact hp.2 (hp' ▸ hx)
  have hsub : openSegment ℝ p x ⊆ F := by
    have hq : p ∈ closure (openSegment ℝ p x) := by
      rw [closure_openSegment]
      exact left_mem_segment ℝ _ _
    have h' := hpre.subset_closure (subset_insert p (openSegment ℝ p x))
      (insert_subset_iff.mpr ⟨hq,subset_closure⟩)
    exact (subset_insert _ _).trans (h'.subset_connectedComponentIn
      (mem_insert _ _) (insert_subset_iff.mpr ⟨hp,hs⟩))
  refine ⟨closure_mono hsub ?_,fun h => (connectedComponentIn_subset U p (interior_subset h)).2 hx⟩
  rw [closure_openSegment]
  exact right_mem_segment ℝ _ _

/-- A single transverse segment across a cyclic edge witnesses two different
inner faces, both having the crossing point on their boundary. -/
theorem Transverse.two_faces {A : Arc} {H : Set Plane} (T : Transverse A H)
    (he : G = H ∪ A.trace) (hw : frontier (rectangle a) ⊆ G)
    (hγ : A.γ T.c ∈ interior (rectangle a))
    (hj : JoinedIn H (A.γ A.l) (A.γ A.r)) :
    ∃ E ∈ innerFaces a G, ∃ F ∈ innerFaces a G, E ≠ F ∧
      A.γ T.c ∈ frontier E ∧ A.γ T.c ∈ frontier F := by
  let x := A.γ T.c
  have hx : x ∈ G := he.symm ▸ Or.inr (show x ∈ A.trace from ⟨_,Ioo_subset_Icc_self T.hc,rfl⟩)
  have hxp : x ∈ segment ℝ T.p T.q := T.on_segment _ T.hp.symm T.hlo.le T.hhi.le
  have hsub : segment ℝ T.p T.q \ {x} ⊆ interior (rectangle a) \ G := by
    have hne : ∀ z ∈ segment ℝ T.p T.q, z ∈ G → z = x := by
      intro z hz hg
      rw [he] at hg
      obtain ⟨t,ht,rfl⟩ := hg.resolve_left (disjoint_left.mp T.avoid hz)
      rw [segment_eq_image] at hz
      obtain ⟨u,hu,eq⟩ := hz
      have h₁ := congrArg (fun w => w T.i) eq
      have h₂ := congrArg (fun w => w T.j) eq
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h₁ h₂
      rw [T.hp,T.hq] at h₂
      have h := T.unique t ht (by rw [T.hp]; linarith)
        (by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr (T.hlo.trans T.hhi).le)])
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (T.hlo.trans T.hhi).le)])
      exact congrArg A.γ h
    have hcov : segment ℝ T.p T.q ⊆ interior (rectangle a) ∪ (closure (rectangle a))ᶜ := by
      intro z hz
      by_contra h
      have eq := hne z hz (hw ⟨by_contra fun h' => h (Or.inr h'),fun h' => h (Or.inl h')⟩)
      exact h (Or.inl (eq.symm ▸ hγ))
    have hinside := (convex_segment T.p T.q).isPreconnected.subset_left_of_subset_union
      isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hcov ⟨x,hxp,hγ⟩
    exact fun z hz => ⟨hinside hz.1,fun h => hz.2 (hne z hz.1 h)⟩
  have hp := hsub ⟨left_mem_segment ℝ _ _,fun h => T.avoids_ends.1 (he ▸ (h.symm ▸ hx : T.p ∈ G))⟩
  have hq := hsub ⟨right_mem_segment ℝ _ _,fun h => T.avoids_ends.2 (he ▸ (h.symm ▸ hx : T.q ∈ G))⟩
  refine ⟨_,⟨T.p,hp,rfl⟩,_,⟨T.q,hq,rfl⟩,?_,face_from_segment hx hp ?_,face_from_segment hx hq ?_⟩
  · intro h
    apply T.separates hj
    rw [← he]
    apply connectedComponentIn_mono _ (sdiff_subset_compl (interior (rectangle a)) G)
    change connectedComponentIn (interior (rectangle a) \ G) T.p =
      connectedComponentIn (interior (rectangle a) \ G) T.q at h
    rw [h]
    exact mem_connectedComponentIn hq
  · exact (sdiff_subset_sdiff (convex_segment _ _ |>.segment_subset (left_mem_segment ℝ _ _) hxp)
      (Subset.refl _)).trans hsub
  · exact (sdiff_subset_sdiff (convex_segment _ _ |>.segment_subset (right_mem_segment ℝ _ _) hxp)
      (Subset.refl _)).trans hsub

/-- A witness of double incidence exists arbitrarily close to any point
in an interior edge core, by choosing a sufficiently short subarc. -/
theorem CyclicGraph.near_two_faces (hg : CyclicGraph G)
    (hw : frontier (rectangle a) ⊆ G) :
    ∃ V : Set Plane, V.Finite ∧
      ∀ x ∈ G ∩ interior (rectangle a), x ∉ V →
        ∀ ε > 0, ∃ z ∈ ball x ε, ∃ E ∈ innerFaces a G, ∃ F ∈ innerFaces a G,
          E ≠ F ∧ z ∈ frontier E ∧ z ∈ frontier F := by
  obtain ⟨B,hB,he,hd,hcyc⟩ := hg
  refine ⟨⋃ A ∈ B, A.ends, hB.biUnion (fun A _ => (finite_singleton _).insert _),?_⟩
  rintro x ⟨hx,hxi⟩ hx' ε hε
  obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (he ▸ hx)
  rw [Arc.trace_eq] at hxA
  obtain ⟨t,ht,rfl⟩ := hxA.resolve_right (fun h => hx' (mem_iUnion₂.mpr ⟨A,hA,h⟩))
  have ho : IsOpen (ball (A.γ t) ε ∩ interior (rectangle a)) := isOpen_ball.inter isOpen_interior
  have hnear := A.cont t (Ioo_subset_Icc_self ht) (ho.mem_nhds ⟨mem_ball_self hε,hxi⟩)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let d := min (r/2) (min (t-A.l) (A.r-t))/2
  have hd₁ : 0 < d := by
    unfold d
    exact div_pos (lt_min (by linarith) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))) (by norm_num)
  have hd₂ : d < r := by unfold d; linarith [min_le_left (r/2) (min (t-A.l) (A.r-t))]
  have hd₃ : A.l < t-d := by
    unfold d
    linarith [min_le_right (r/2) (min (t-A.l) (A.r-t)),min_le_left (t-A.l) (A.r-t),ht.1]
  have hd₄ : t+d < A.r := by
    unfold d
    linarith [min_le_right (r/2) (min (t-A.l) (A.r-t)),min_le_right (t-A.l) (A.r-t),ht.2]
  have hlt : t-d < t+d := by linarith
  have hsub := Icc_subset_Icc hd₃.le hd₄.le
  obtain ⟨K,hK⟩ := A.lip
  let C : Arc := ⟨A.γ,t-d,t+d,hlt,A.cont.mono hsub,⟨K,hK.mono hsub⟩,
    A.inj.mono (Ico_subset_Ico hd₃.le hd₄.le),by
      intro s hs h
      exact hs.2.ne (A.inj ⟨hd₃.le.trans hs.1.le,hs.2.trans hd₄⟩
        ⟨hd₃.le.trans hlt.le,hd₄⟩ h)⟩
  let H := G \ C.core
  have hH : IsClosed H := isOpen_compl_iff.mp (open_subarc hB he hd hA hd₃.le hd₄.le hlt)
  have hC : C.trace ⊆ A.trace := image_mono hsub
  have hCG : C.trace ⊆ G := hC.trans (he.symm ▸ subset_iUnion₂ (s := fun A _ => A.trace) A hA)
  have hEq : G = H ∪ C.trace := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset sdiff_subset hCG)
    by_cases h : z ∈ C.core
    · exact Or.inr (image_mono Ioo_subset_Icc_self h)
    · exact Or.inl ⟨hz,h⟩
  obtain ⟨L,hL,hL',hLG⟩ := hcyc A hA
  have hj := C.return_path hCG hH hL (hC.trans hL') hLG
  obtain ⟨T⟩ := C.transverse hH (disjoint_sdiff_right)
  have hTc : T.c ∈ Icc (t-d) (t+d) := Ioo_subset_Icc_self T.hc
  have hT := hr' ⟨mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;>
    linarith [hTc.1,hTc.2]),hsub hTc⟩
  exact ⟨_,hT.1,T.two_faces hEq hw hT.2 hj⟩

end Excursions


/-- A finite union of intersections of pairs of face boundaries is closed.
Thus the nearby witnesses of double incidence give actual incidences. -/
theorem Dissection.internal_two_faces (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hg : CyclicGraph G) (hw : frontier (rectangle a) ⊆ G) :
    ∃ V : Set Plane, V.Finite ∧
      ∀ x ∈ G ∩ interior (rectangle a), x ∉ V →
        ∃ E ∈ innerFaces a G, ∃ F ∈ innerFaces a G,
          E ≠ F ∧ x ∈ frontier E ∧ x ∈ frontier F := by
  let F := innerFaces a G
  let S := ⋃ E ∈ F, ⋃ B ∈ F, ⋃ _ : E ≠ B, frontier E ∩ frontier B
  have hf : F.Finite := (D.reduced_faces_card hs hg.embedded.closed).1
  have hc : IsClosed S := hf.isClosed_biUnion fun _ _ =>
    hf.isClosed_biUnion fun _ _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_frontier.inter isClosed_frontier
  obtain ⟨V,hV,h⟩ := hg.near_two_faces hw
  refine ⟨V,hV,fun x hx hx' => ?_⟩
  have hS : x ∈ S := by
    rw [← hc.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z,hz,E,hE,B,hB,hne,he,hb⟩ := h x hx hx' ε hε
    exact ⟨z,mem_iUnion₂.mpr ⟨E,hE,mem_iUnion₂.mpr ⟨B,hB,mem_iUnion.mpr ⟨hne,he,hb⟩⟩⟩,
      by rw [dist_comm]; exact mem_ball.mp hz⟩
  obtain ⟨E,hE,hxE⟩ := mem_iUnion₂.mp hS
  obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hxE
  obtain ⟨hne,he,hb⟩ := mem_iUnion.mp hxB
  exact ⟨E,hE,B,hB,hne,he,hb⟩

end Ritangle2020
