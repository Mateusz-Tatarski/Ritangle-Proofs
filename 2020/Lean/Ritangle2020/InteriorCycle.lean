module

public import Ritangle2020.Reduction

@[expose] public section

/-! A cycle using only internal edges forces a face with no wall segment.
The proof uses the single-crossing separation result and connectedness
of the exterior of the rectangle. -/
namespace Ritangle2020
open Set MeasureTheory Excursions
open scoped ENNReal

theorem exterior_preconnected (a : ℝ) : IsPreconnected (rectangle a)ᶜ := by
  let L := {x : Plane | x 0 < 0}
  let R := {x : Plane | a < x 0}
  let D := {x : Plane | x 1 < 0}
  let U := {x : Plane | 1 < x 1}
  have h (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
  have hl : IsPreconnected L := (convex_halfSpace_lt (h 0) 0).isPreconnected
  have hr : IsPreconnected R := (convex_halfSpace_gt (h 0) a).isPreconnected
  have hd : IsPreconnected D := (convex_halfSpace_lt (h 1) 0).isPreconnected
  have hu : IsPreconnected U := (convex_halfSpace_gt (h 1) 1).isPreconnected
  have he : (rectangle a)ᶜ = ((L ∪ D) ∪ R) ∪ U := by
    ext x
    simp only [rectangle,mem_compl_iff,mem_ofPred_eq,mem_union,L,R,D,U]
    grind
  rw [he]
  exact IsPreconnected.union (Wide.point (-1) 2) (Or.inl (Or.inl (by simp [L]))) (by simp [U])
    (IsPreconnected.union (Wide.point (a+1) (-1)) (Or.inr (by simp [D])) (by simp [R])
      (IsPreconnected.union (Wide.point (-1) (-1)) (by simp [L]) (by simp [D]) hl hd) hr) hu

theorem Excursions.Arc.bounded_side (B : Arc) (hb : B.γ B.l = B.γ B.r)
    {a : ℝ} (hs : B.trace ⊆ rectangle a) :
    ∃ x ∉ B.trace, connectedComponentIn B.traceᶜ x ⊆ rectangle a := by
  let H : Set Plane := {B.γ B.l}
  have hd : Disjoint B.core H := by
    rw [disjoint_left]
    rintro _ ⟨s,ht,rfl⟩ h
    exact ht.1.ne' (B.inj (Ioo_subset_Ico_self ht) ⟨le_rfl,B.lt⟩ h)
  obtain ⟨T⟩ := B.transverse isClosed_singleton hd
  have h := T.separates (hb ▸ JoinedIn.refl (show B.γ B.l ∈ H from rfl))
  have he : H ∪ B.trace = B.trace :=
    union_eq_self_of_subset_left (singleton_subset_iff.mpr ⟨_,left_mem_Icc.mpr B.lt.le,rfl⟩)
  rw [he] at h
  obtain ⟨hp,hq⟩ := T.avoids_ends
  rw [he] at hp hq
  by_cases hc : connectedComponentIn B.traceᶜ T.p ⊆ rectangle a
  · exact ⟨T.p,hp,hc⟩
  refine ⟨T.q,hq,?_⟩
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hc
  have hzy := (exterior_preconnected a).subset_connectedComponentIn hz'
    (compl_subset_compl.mpr hs) hn
  have hy' : y ∈ connectedComponentIn B.traceᶜ T.p := by
    rw [connectedComponentIn_eq hz]
    exact hzy
  exact h (by rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy]
              exact mem_connectedComponentIn hq)

variable {a : ℝ} {G : Set Plane}

theorem Dissection.interior_cycle_face (D : Dissection a) (hs : G ⊆ D.supportSet)
    (B : Arc) (hb : B.γ B.l = B.γ B.r) (hB : B.trace ⊆ G) :
    ∃ E ∈ innerFaces a G, frontier E ∩ frontier (rectangle a) ⊆ B.trace := by
  have hrect : G ⊆ rectangle a :=
    hs.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  obtain ⟨x,hx,hr⟩ := B.bounded_side hb (hB.trans hrect)
  let U := connectedComponentIn B.traceᶜ x
  have ho : IsOpen U := B.compact.isClosed.isOpen_compl.connectedComponentIn
  have hu : U.Nonempty := ⟨x,mem_connectedComponentIn hx⟩
  have hne : ¬ U ⊆ G := fun h =>
    (ho.measure_pos volume hu).ne' (measure_mono_null (h.trans hs) D.support_area_zero)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hne
  have hiy : y ∈ interior (rectangle a) \ G := ⟨interior_maximal hr ho hy,hy'⟩
  let E := connectedComponentIn (interior (rectangle a) \ G) y
  have hsub : E ⊆ U := by
    rw [show U = connectedComponentIn B.traceᶜ y from connectedComponentIn_eq hy]
    exact connectedComponentIn_mono _ (fun z hz h => hz.2 (hB h))
  refine ⟨E,⟨y,hiy,rfl⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  by_contra hn
  have hcl : z ∈ closure U := closure_mono hsub hz.1
  have hz'' := closure_component_subset_union B.compact.isClosed x hcl
  exact hz'.2 (interior_maximal hr ho (hz''.resolve_right hn))


/-- A wall contact of positive length for every face excludes all
cycles made entirely of internal edges, even if a vertex is on a wall. -/
theorem Dissection.cycle_touches_wall (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hw : frontier (rectangle a) ⊆ G)
    (hwall : ∀ E ∈ innerFaces a G, 0 < μH[1] (frontier E ∩ frontier (rectangle a)))
    {E : Set Arc} (hE : E.Finite) (he : G = ⋃ A ∈ E, A.trace)
    (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    (B : Arc) (hb : B.γ B.l = B.γ B.r) (hB : B.trace ⊆ G) :
    ∃ A ∈ E, A.trace ⊆ B.trace ∧ A.core ⊆ frontier (rectangle a) := by
  obtain ⟨F,hF,hsub⟩ := D.interior_cycle_face hs B hb hB
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  let V := ⋃ A ∈ E, A.ends
  have hv : V.Finite := hE.biUnion (fun A _ => (finite_singleton _).insert _)
  have h : ¬frontier F ∩ frontier (rectangle a) ⊆ V := fun h' =>
    (hwall F hF).ne' (measure_mono_null h' (hv.measure_zero _))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  have hxB := hsub hx
  rw [loop_edges hE he hd hB hb] at hxB
  obtain ⟨A,ha,hxA⟩ := mem_iUnion₂.mp hxB
  obtain ⟨hAB,hxA⟩ := mem_iUnion.mp hxA
  rw [A.trace_eq] at hxA
  have hxcore := hxA.resolve_right (fun h => hx' (mem_iUnion₂.mpr ⟨A,ha,h⟩))
  have hr : G ⊆ rectangle a :=
    hs.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  exact ⟨A,ha,hAB,(edge_core_cases D.width hE he hd hw hr ha).resolve_left
    (fun h => hx.2.2 (h hxcore))⟩

end Ritangle2020
