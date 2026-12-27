module

public import Ritangle2020.FaceLimit
public import Ritangle2020.ClassCount

@[expose] public section

/-! Adding an internal edge changes the number of inner faces by at
most one. The old face containing the open arc is the only candidate
for a split, and its descendants cannot include three distinct faces. -/
namespace Ritangle2020
open Set Excursions
variable {a : ℝ} {H G : Set Plane}

theorem Dissection.innerFaces_growth (D : Dissection a) (hc : IsClosed H)
    (hw : frontier (rectangle a) ⊆ H) (A : Arc) (hends : A.ends ⊆ H)
    (hd : Disjoint A.core H) (hint : A.core ⊆ interior (rectangle a))
    (hs : H ∪ A.trace ⊆ D.supportSet) :
    (innerFaces a (H ∪ A.trace)).ncard ≤ (innerFaces a H).ncard + 1 := by
  classical
  let G := H ∪ A.trace
  let U := interior (rectangle a) \ H
  let U' := interior (rectangle a) \ G
  let F := innerFaces a H
  let F' := innerFaces a G
  have hg : IsClosed G := hc.union A.compact.isClosed
  have hf : F.Finite := (D.reduced_faces_card (subset_union_left.trans hs) hc).1
  have hf' : F'.Finite := (D.reduced_faces_card hs hg).1
  have hsub : U' ⊆ U := sdiff_subset_sdiff_right subset_union_left
  let c := (A.l+A.r)/2
  have hx : A.γ c ∈ A.core := ⟨c,⟨by unfold c; linarith [A.lt],by unfold c; linarith [A.lt]⟩,rfl⟩
  have hcore : A.core ⊆ U := fun x hx => ⟨hint hx,disjoint_left.mp hd hx⟩
  let S := connectedComponentIn U (A.γ c)
  have hS : S ∈ F := ⟨_,hcore hx,rfl⟩
  have hs' : A.core ⊆ S := (isPreconnected_Ioo.image A.γ
    (A.cont.mono Ioo_subset_Icc_self)).subset_connectedComponentIn hx hcore
  let T := {E ∈ F' | E ⊆ S}
  have hT : T.ncard ≤ 2 := by
    by_contra! h
    obtain ⟨E,hE,B,hB,C,hC,hEB,hEC,hBC⟩ := (two_lt_ncard (hf'.subset (show T ⊆ F' from fun _ h => h.1))).mp h
    obtain ⟨p,hp,rfl⟩ := hE.1
    obtain ⟨q,hq,rfl⟩ := hB.1
    obtain ⟨r,hr,rfl⟩ := hC.1
    have hp' := hE.2 (mem_connectedComponentIn hp)
    have hq' := hB.2 (mem_connectedComponentIn hq)
    have hr' := hC.2 (mem_connectedComponentIn hr)
    have hpr : p ∈ connectedComponentIn Hᶜ r := by
      apply connectedComponentIn_mono _ (sdiff_subset_compl _ _)
      rw [← connectedComponentIn_eq hr']
      exact hp'
    have hqr : q ∈ connectedComponentIn Hᶜ r := by
      apply connectedComponentIn_mono _ (sdiff_subset_compl _ _)
      rw [← connectedComponentIn_eq hr']
      exact hq'
    have hw' := hw.trans (subset_union_left : H ⊆ G)
    exact no_triple_split D.width hw' hc A rfl hends hd hp hq hr hpr hqr
      (face_points_separated hw' hp hEB) (face_points_separated hw' hp hEC)
      (face_points_separated hw' hq hBC)
  have hcover : F' ⊆ (F \ {S}) ∪ T := by
    rintro E ⟨p,hp,rfl⟩
    have hE : connectedComponentIn U' p ⊆ connectedComponentIn U p :=
      connectedComponentIn_mono _ hsub
    by_cases h : connectedComponentIn U p = S
    · exact Or.inr ⟨⟨p,hp,rfl⟩,h ▸ hE⟩
    have h' : connectedComponentIn U p ⊆ U' := by
      intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      refine ⟨hy'.1,fun hz => ?_⟩
      rcases hz with hz|hz
      · exact hy'.2 hz
      rw [A.trace_eq] at hz
      rcases hz with hz|hz
      · exact h ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq (hs' hz)).symm)
      · exact hy'.2 (hends hz)
    have he := Subset.antisymm hE
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hsub hp)) h')
    change connectedComponentIn U' p ∈ (F \ {S}) ∪ T
    exact Or.inl ⟨he.symm ▸ (show connectedComponentIn U p ∈ F from ⟨p,hsub hp,rfl⟩),he.trans_ne h⟩
  have h₁ := (ncard_le_ncard hcover (hf.sdiff.union (hf'.subset (fun _ h => h.1)))).trans
    (ncard_union_le _ _)
  have h₂ := ncard_sdiff_singleton_add_one hS hf
  change F'.ncard ≤ F.ncard + 1
  omega

end Ritangle2020
