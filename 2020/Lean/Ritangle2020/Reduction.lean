module

public import Ritangle2020.EdgeArms
public import Ritangle2020.ArcSeparation
public import Ritangle2020.LoopExtraction

@[expose] public section

/-! Graph reduction for the original Dissection type. -/
namespace Ritangle2020
open Set MeasureTheory Excursions
open scoped ENNReal
noncomputable section

variable {a : ℝ} {G : Set Plane}

theorem Dissection.finite_graph (D : Dissection a) :
    ∃ (G : Set Plane) (p : Fin 4 → Plane), (∀ i, p i ∈ D.pieces i) ∧
      IsCompact G ∧ G ⊆ D.supportSet ∧ frontier (rectangle a) ⊆ G ∧
      (innerFaces a G).ncard = 4 ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal ≤ D.length ∧
      CyclicGraph G ∧
      ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
           D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧
             volume E = ENNReal.ofReal (a/4) := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hp' := fun i => (hp i).1
  obtain ⟨G,hG⟩ := D.cyclic_graph_of_separators (excursion_separation D) p hp'
    (D.simple_separators p hp')
  exact ⟨G,p,hp',hG⟩

/-- The arm parametrisations use the orientation of the graph edges. -/
def Represents {D : Dissection a} (γ : CutArc D) (A : Arc) : Prop :=
  γ.core = A.core ∧ Wide.point (γ.x 0) (γ.y 0) = A.γ A.l ∧
    Wide.point (γ.x 1) (γ.y 1) = A.γ A.r

theorem Dissection.internal_arms (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hw : frontier (rectangle a) ⊆ G) (hg : CyclicGraph G) :
    ∃ (E : Finset Arc) (I : Finset Arc) (γ : ↥I → CutArc D),
      G = ⋃ A ∈ E, A.trace ∧
      (E : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace) ∧
      (∀ A ∈ E, A.γ A.l ≠ A.γ A.r ∧
        ∃ B : Arc, B.γ B.l = B.γ B.r ∧ A.trace ⊆ B.trace ∧ B.trace ⊆ G) ∧
      I ⊆ E ∧ (∀ A ∈ E, A ∉ I → A.core ⊆ frontier (rectangle a)) ∧
      (∀ A, Represents (γ A) A.val) ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal =
        ∑ A : ↥I, armLength (γ A).y (γ A).x := by
  classical
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨E,hE,he,hd,hcyc⟩ := hg.refine_edges
  let I := hE.toFinset.filter fun A => A.core ⊆ interior (rectangle a)
  have hI (A : Arc) : A ∈ I ↔ A ∈ E ∧ A.core ⊆ interior (rectangle a) := by
    simp [I]
  have hrect : G ⊆ rectangle a :=
    hs.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  have hwall (A : Arc) (ha : A ∈ E) (hn : A ∉ I) : A.core ⊆ frontier (rectangle a) :=
    (edge_core_cases D.width hE he hd hw hrect ha).resolve_left (fun h => hn ((hI A).mpr ⟨ha,h⟩))
  have hcore (A : Arc) (ha : A ∈ E) : A.core ⊆ G := by
    intro x hx
    rw [he]
    exact mem_iUnion₂.mpr ⟨A,ha,image_mono Ioo_subset_Icc_self hx⟩
  have harm (A : ↥I) : ∃ γ : CutArc D, Represents γ A.val := by
    obtain ⟨ha,hint⟩ := (hI A.val).mp A.property
    exact A.val.as_cutArc (hcyc _ ha).1
      (fun x hx => ⟨(hs (hcore _ ha hx)).resolve_right (fun h => h.2 (hint hx)),hint hx⟩)
  choose γ hγ using harm
  refine ⟨hE.toFinset,I,γ,by simpa using he,by simpa using hd,by simpa using hcyc,
    Finset.filter_subset _ _,fun A ha => hwall A (hE.mem_toFinset.mp ha),hγ,?_⟩

  let V := ⋃ A ∈ E, A.ends
  have hv : V.Finite := hE.biUnion (fun A _ => (finite_singleton _).insert _)
  let U := ⋃ A : ↥I, (γ A).core
  have hsub : U ⊆ G ∩ interior (rectangle a) := by
    intro x hx
    obtain ⟨A,hx⟩ := mem_iUnion.mp hx
    rw [(hγ A).1] at hx
    obtain ⟨ha,hi⟩ := (hI A.val).mp A.property
    exact ⟨hcore _ ha hx,hi hx⟩
  have hcover : G ∩ interior (rectangle a) ⊆ U ∪ V := by
    rintro x ⟨hx,hi⟩
    rw [he] at hx
    obtain ⟨A,ha,hx⟩ := mem_iUnion₂.mp hx
    rw [A.trace_eq] at hx
    rcases hx with hc|hc
    · have h : A ∈ I := by
        by_contra hn
        exact (hwall A ha hn hc).2 hi
      exact Or.inl (mem_iUnion.mpr ⟨⟨A,h⟩,by rw [(hγ ⟨A,h⟩).1]; exact hc⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨A,ha,hc⟩)
  have hmeas : μH[1] (G ∩ interior (rectangle a)) = μH[1] U :=
    le_antisymm ((measure_mono hcover).trans ((measure_union_le _ _).trans
      (by rw [hv.measure_zero _,add_zero]))) (measure_mono hsub)
  have hpair : Pairwise (fun A B : ↥I => Disjoint (γ A).core (γ B).core) := by
    intro A B hn
    rw [(hγ A).1,(hγ B).1]
    exact (hd ((hI A.val).mp A.property).1 ((hI B.val).mp B.property).1
      (fun h => hn (Subtype.ext h))).mono_right (image_mono Ioo_subset_Icc_self)
  have hf (A : ↥I) : μH[1] (γ A).core ≠ ∞ :=
    ((measure_mono ((γ A).core_sub.trans inter_subset_left)).trans_lt D.finiteLength).ne
  rw [hmeas,measure_iUnion hpair (fun A => (γ A).core_measurable),tsum_fintype,
    ENNReal.toReal_sum (fun A _ => hf A)]
  exact Finset.sum_congr rfl (fun A _ => (γ A).length_eq.symm)

end
end Ritangle2020

