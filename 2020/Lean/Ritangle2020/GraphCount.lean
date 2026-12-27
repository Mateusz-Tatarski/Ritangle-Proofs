module

public import Ritangle2020.EulerFormula
public import Ritangle2020.InteriorCycle

@[expose] public section

/-! If all faces have wall contact of positive length, the graph is
path connected and the Euler count of its internal edges is exact. -/
namespace Ritangle2020
open Set Excursions MeasureTheory
open scoped ENNReal

variable {a : ℝ} {G : Set Plane}

theorem Dissection.connected_graph (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hw : frontier (rectangle a) ⊆ G) (hg : CyclicGraph G)
    (hwall : ∀ E ∈ innerFaces a G, 0 < μH[1] (frontier E ∩ frontier (rectangle a))) :
    IsPathConnected G := by
  obtain ⟨S,hS,he,hd,hcyc⟩ := hg
  obtain ⟨W,_,hW⟩ := wall_cycle D.width
  have hW' : W.trace ⊆ G := hW.symm ▸ hw
  obtain ⟨z,hz⟩ := W.pathConnected.nonempty
  refine ⟨z,hW' hz,?_⟩
  intro x hx
  obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (he ▸ hx)
  obtain ⟨B,hb,hAB,hBG⟩ := hcyc A hA
  obtain ⟨C,_,hc,hc'⟩ := D.cycle_touches_wall hs hw hwall hS he hd B hb hBG
  have hy : C.γ ((C.l+C.r)/2) ∈ C.core := ⟨_,⟨by linarith [C.lt],by linarith [C.lt]⟩,rfl⟩
  have hy' : C.γ ((C.l+C.r)/2) ∈ W.trace := hW.symm ▸ hc' hy
  exact ((W.pathConnected.joinedIn _ hz _ hy').mono hW').trans
    ((B.pathConnected.joinedIn _ (hc (image_mono Ioo_subset_Icc_self hy)) _ (hAB hxA)).mono hBG)

theorem Dissection.four_face_edge_count (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hw : frontier (rectangle a) ⊆ G) (hg : CyclicGraph G)
    (hface : (innerFaces a G).ncard = 4)
    (hwall : ∀ E ∈ innerFaces a G, 0 < μH[1] (frontier E ∩ frontier (rectangle a)))
    (I : Finset Arc) (hsub : ∀ A ∈ I, A.trace ⊆ G)
    (hi : ∀ A ∈ I, A.core ⊆ interior (rectangle a))
    (hd : (I : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace))
    (he : G = frontier (rectangle a) ∪ ⋃ A ∈ I, A.trace) :
    let V := ⋃ A ∈ I, A.ends
    I.card = (V ∩ interior (rectangle a)).ncard + 3 := by
  classical
  let V := ⋃ A ∈ I, A.ends
  obtain ⟨W,_,hW⟩ := wall_cycle D.width
  obtain ⟨z,hz⟩ := W.pathConnected.nonempty
  have hz' := hW ▸ hz
  let V' := insert z V
  have hv : V'.Finite := (I.finite_toSet.biUnion (fun A _ => (finite_singleton _).insert _)).insert _
  have hends (A : Arc) (ha : A ∈ I) : A.ends ⊆ V := fun _ hx => mem_iUnion₂.mpr ⟨A,ha,hx⟩
  have hvs : V' ⊆ G := by
    rintro x (rfl|hx)
    · exact hw hz'
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
    exact hsub A hA (A.trace_eq.symm ▸ (Or.inr hx : x ∈ A.core ∪ A.ends))
  have hdis : ∀ A ∈ I, Disjoint A.core (frontier (rectangle a) ∪ V') := by
    intro A hA
    rw [disjoint_left]
    rintro x hx (h|rfl|hv')
    · exact h.2 (hi A hA hx)
    · exact hz'.2 (hi A hA hx)
    obtain ⟨B,hB,hx'⟩ := mem_iUnion₂.mp hv'
    by_cases e : A = B
    · subst B
      obtain ⟨s,hss,rfl⟩ := hx
      rcases hx' with hx'|hx'
      · exact hss.1.ne' (A.inj (Ioo_subset_Ico_self hss) (left_mem_Ico.mpr A.lt) hx')
      · exact A.last s hss hx'
    · exact disjoint_left.mp (hd hA hB e) hx (B.trace_eq.symm ▸ (Or.inr hx' : x ∈ B.core ∪ B.ends))
  have h := D.euler_count hv (hvs.trans hs) ⟨z,Or.inl rfl,hz'⟩ I
    (fun A ha => (hsub A ha).trans hs) (fun A ha => (hends A ha).trans (subset_insert _ _))
    hdis hi (fun _ ha _ hb hn => (hd ha hb hn).mono_right (image_mono Ioo_subset_Icc_self))
  have he' : (frontier (rectangle a) ∪ V') ∪ ⋃ A ∈ I, A.trace = G :=
    Subset.antisymm (union_subset (union_subset hw hvs) (iUnion₂_subset hsub))
      (he.symm ▸ union_subset (subset_union_left.trans subset_union_left) subset_union_right)
  have hcnt : pathCount V' G = 1 := by
    have hc := D.connected_graph hs hw hg hwall
    have eq : range (fun v : V' => pathComponentIn G v.val) = {G} := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact Subset.antisymm pathComponentIn_subset
          (hc.subset_pathComponentIn (hvs v.property) subset_rfl)
      · rintro rfl
        exact ⟨⟨z,Or.inl rfl⟩,Subset.antisymm pathComponentIn_subset
          (hc.subset_pathComponentIn (hw hz') subset_rfl)⟩
    rw [pathCount,eq,ncard_singleton]
  have hv' : V' ∩ interior (rectangle a) = V ∩ interior (rectangle a) := by
    ext x
    constructor
    · rintro ⟨rfl|hx,hi⟩
      · exact (hz'.2 hi).elim
      exact ⟨hx,hi⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  dsimp only at h
  rw [he',hcnt,hface,hv'] at h
  change I.card = (V ∩ interior (rectangle a)).ncard + 3
  omega

end Ritangle2020

