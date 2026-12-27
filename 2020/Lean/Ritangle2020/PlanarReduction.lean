module

public import Ritangle2020.GraphCount
public import Ritangle2020.Span

@[expose] public section

/-! Consolidated geometric data for the two lower-bound problems. -/
namespace Ritangle2020
open Set Excursions MeasureTheory
open scoped ENNReal

variable {a : ℝ}

theorem Excursions.Arc.trace_on_wall (A : Arc)
    (h : A.core ⊆ frontier (rectangle a)) : A.trace ⊆ frontier (rectangle a) := by
  have hc : closure (Ioo A.l A.r) = Icc A.l A.r := closure_Ioo A.lt.ne
  have hf := A.cont
  rw [← hc] at hf
  rw [Arc.trace,← hc]
  exact hf.image_closure.trans (closure_minimal h isClosed_frontier)

/-- The reduction keeps the four face areas and charges only the internal
edges. Every edge lies on a simple cycle. -/
structure ReducedGraph (D : Dissection a) where
  G : Set Plane
  marks : Fin 4 → Plane
  marked : ∀ i, marks i ∈ D.pieces i
  compact : IsCompact G
  support : G ⊆ D.supportSet
  walls : frontier (rectangle a) ⊆ G
  faceCount : (innerFaces a G).ncard = 4
  cyclic : CyclicGraph G
  agreement : ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (marks i)
    D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧ volume E = ENNReal.ofReal (a/4)
  edges : Finset Arc
  internal : Finset Arc
  arms : ↥internal → CutArc D
  cover : G = ⋃ A ∈ edges, A.trace
  disjoint : (edges : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace)
  cycles : ∀ A ∈ edges, A.γ A.l ≠ A.γ A.r ∧
    ∃ B : Arc, B.γ B.l = B.γ B.r ∧ A.trace ⊆ B.trace ∧ B.trace ⊆ G
  subset : internal ⊆ edges
  wallEdges : ∀ A ∈ edges, A ∉ internal → A.core ⊆ frontier (rectangle a)
  paths : ∀ A, Represents (arms A) A.val
  length : (μH[1] (G ∩ interior (rectangle a))).toReal =
    ∑ A : ↥internal, armLength (arms A).y (arms A).x
  bound : (μH[1] (G ∩ interior (rectangle a))).toReal ≤ D.length

theorem Dissection.planar_reduction (D : Dissection a) : Nonempty (ReducedGraph D) := by
  obtain ⟨G,p,hp,hc,hs,hw,hn,hl,hg,ha⟩ := D.finite_graph
  obtain ⟨E,I,γ,he,hd,hcyc,hi,hw',hγ,hlen⟩ := D.internal_arms hs hw hg
  exact ⟨⟨G,p,hp,hc,hs,hw,hn,hg,ha,E,I,γ,he,hd,hcyc,hi,hw',hγ,hlen,hl⟩⟩

namespace ReducedGraph
variable {D : Dissection a} (R : ReducedGraph D)

theorem internal_cover : R.G = frontier (rectangle a) ∪ ⋃ A ∈ R.internal, A.trace := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (R.cover ▸ hx)
    by_cases h : A ∈ R.internal
    · exact Or.inr (mem_iUnion₂.mpr ⟨A,h,hxA⟩)
    exact Or.inl (A.trace_on_wall (R.wallEdges A hA h) hxA)
  · exact union_subset R.walls (iUnion₂_subset fun A hA =>
      R.cover.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A (R.subset hA))

theorem face_perimeters :
    ∑ E ∈ (D.reduced_faces_card R.support R.compact.isClosed).1.toFinset,
      (μH[1] (frontier E ∩ interior (rectangle a))).toReal =
        2 * ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x := by
  rw [← R.length]
  exact D.internal_length_sum R.support R.cyclic R.walls

theorem vertical_perimeters :
    ∑ E ∈ (D.reduced_faces_card R.support R.compact.isClosed).1.toFinset,
      (μH[1] (frontier E ∩ verticalWalls a)).toReal = 2 :=
  D.vertical_length_sum R.support R.cyclic.embedded R.walls

theorem edge_count :
    (∃ F ∈ innerFaces a R.G, μH[1] (frontier F ∩ frontier (rectangle a)) = 0) ∨
    (IsPathConnected R.G ∧
      R.internal.card = ((⋃ A ∈ R.internal, A.ends) ∩ interior (rectangle a)).ncard + 3 ∧
      ∀ B : Arc, B.γ B.l = B.γ B.r → B.trace ⊆ R.G →
        ∃ A ∈ R.edges, A.trace ⊆ B.trace ∧ A.core ⊆ frontier (rectangle a)) := by
  by_cases h : ∃ F ∈ innerFaces a R.G, μH[1] (frontier F ∩ frontier (rectangle a)) = 0
  · exact Or.inl h
  have hw : ∀ F ∈ innerFaces a R.G, 0 < μH[1] (frontier F ∩ frontier (rectangle a)) :=
    fun F hF => pos_of_ne_zero (fun e => h ⟨F,hF,e⟩)
  refine Or.inr ⟨D.connected_graph R.support R.walls R.cyclic hw,?_,?_⟩
  · apply D.four_face_edge_count R.support R.walls R.cyclic R.faceCount hw R.internal
    · exact fun A ha => R.cover.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A (R.subset ha)
    · intro A ha
      have hγ := R.paths ⟨A,ha⟩
      exact hγ.1 ▸ (R.arms ⟨A,ha⟩).core_sub.trans inter_subset_right
    · exact R.disjoint.mono R.subset
    · exact R.internal_cover
  · exact D.cycle_touches_wall R.support R.walls hw R.edges.finite_toSet R.cover R.disjoint

/-- The graph itself gives an admissible dissection. This supplies the
reverse implication when comparing the two minimisation problems. -/
noncomputable def faces (i : Fin 4) : Set Plane :=
  connectedComponentIn (interior (rectangle a) \ R.G) (R.marks i)

theorem faces_open (i : Fin 4) : IsOpen (R.faces i) :=
  (isOpen_interior.sdiff R.compact.isClosed).connectedComponentIn

theorem faces_nonempty (i : Fin 4) : (R.faces i).Nonempty :=
  ⟨R.marks i,(R.agreement i).1 (R.marked i)⟩

theorem faces_disjoint : Pairwise (fun i j => Disjoint (R.faces i) (R.faces j)) := by
  intro i j hij
  rw [disjoint_left]
  intro x hx hy
  have e : R.faces i = R.faces j :=
    (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
  have hs : R.marks i ∈ R.faces j := e ▸ (show R.marks i ∈ R.faces i from (R.agreement i).1 (R.marked i))
  have h : R.marks i ∉ D.pieces j :=
    fun he => disjoint_left.mp (D.disjoint hij) (R.marked i) he
  exact D.piece_outside_support i (R.marked i) ((R.agreement j).2.1 ⟨hs,h⟩)

noncomputable def asDissection : Dissection a where
  width := D.width
  cuts := R.G
  closed := R.compact.isClosed
  contained := R.support.trans (union_subset D.contained (fun x hx => ((frontier_coords a x).mp hx).1))
  finiteLength := (measure_mono R.support).trans_lt D.support_length
  pieces := R.faces
  isOpen := R.faces_open
  connected := fun i => ⟨R.faces_nonempty i,isPreconnected_connectedComponentIn⟩
  disjoint := R.faces_disjoint
  cover := by
    apply Subset.antisymm (iUnion_subset fun _ => connectedComponentIn_subset _ _)
    intro x hx
    have hi : connectedComponentIn (interior (rectangle a) \ R.G) x ∈ innerFaces a R.G :=
      ⟨x,hx,rfl⟩
    rw [D.reduced_faces R.support R.compact.isClosed R.marked] at hi
    obtain ⟨i,hi⟩ := hi
    dsimp only at hi
    exact mem_iUnion.mpr ⟨i,by rw [hi]; exact mem_connectedComponentIn hx⟩
  equalArea := fun i => (R.agreement i).2.2

theorem asDissection_length :
    R.asDissection.length = ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x :=
  R.length

end ReducedGraph

/-- A lower bound for all the original closed cuts is equivalent to the
same bound for the sums of arclengths in the finite graph reduction. -/
theorem lower_iff_graphs (a L : ℝ) :
    (∀ D : Dissection a, L ≤ D.length) ↔
      ∀ (D : Dissection a) (R : ReducedGraph D),
        L ≤ ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x := by
  constructor
  · intro h D R
    rw [← R.asDissection_length]
    exact h R.asDissection
  · intro h D
    obtain ⟨R⟩ := D.planar_reduction
    exact (h D R).trans (R.length.symm ▸ R.bound)


end Ritangle2020
