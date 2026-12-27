module

public import Ritangle2020.Forest

@[expose] public section

/-! A single tree of internal edges divides the rectangle into as many
faces as it has wall leaves. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory Excursions SimpleGraph
open scoped Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)
    (U : R.forest.ConnectedComponent)

def treeEdges : Finset Arc := (R.internal.attach.filter fun A => R.first A ∈ U.supp).image Subtype.val

def treeLeaves : Set R.Leaf := {l | Sum.inr l ∈ U.supp}

def treeGraph : Set Plane := frontier (rectangle a) ∪ ⋃ A ∈ R.treeEdges U, A.trace

def treeVertices : Set Plane := ⋃ A ∈ R.treeEdges U, A.ends

theorem treeEdges_iff (A : Arc) :
    A ∈ R.treeEdges U ↔ ∃ B : ↥R.internal, R.first B ∈ U.supp ∧ B.val = A := by
  simp [treeEdges]

theorem treeEdges_sub : R.treeEdges U ⊆ R.internal := by
  intro A hA
  obtain ⟨B,_,rfl⟩ := (R.treeEdges_iff U A).mp hA
  exact B.property

theorem treeEdges_mem (A : ↥R.internal) :
    A.val ∈ R.treeEdges U ↔ R.first A ∈ U.supp := by
  rw [R.treeEdges_iff]
  exact ⟨fun ⟨B,hB,e⟩ => (Subtype.ext e : B = A) ▸ hB,fun h => ⟨A,h,rfl⟩⟩

theorem treeEnds (A : ↥R.internal) (h : A.val ∈ R.treeEdges U) :
    R.first A ∈ U.supp ∧ R.last A ∈ U.supp := by
  have h' := (R.treeEdges_mem U A).mp h
  exact ⟨h',(U.mem_supp_congr_adj ((R.forest_adj _ _).mpr ⟨A,rfl⟩)).mp h'⟩

theorem tree_edge_iff {A : ↥R.internal} {x : R.Vertex} (hx : x ∈ R.edge A) :
    A.val ∈ R.treeEdges U ↔ x ∈ U.supp := by
  rw [R.treeEdges_mem]
  rcases Sym2.mem_iff.mp hx with rfl|rfl
  · rfl
  · exact U.mem_supp_congr_adj ((R.forest_adj _ _).mpr ⟨A,rfl⟩)

theorem vertex_incident (x : R.Vertex) : ∃ A, x ∈ R.edge A := by
  cases x with
  | inl x =>
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp x.property.1
    exact ⟨⟨A,hA⟩,(R.incident_iff _ x).mpr hx⟩
  | inr x => exact ⟨x.1,(R.leaf_incident_iff _ x).mpr rfl⟩

theorem tree_vertex_mem (x : R.Vertex) (hx : x ∈ U.supp) : R.pos x ∈ R.treeVertices U := by
  obtain ⟨A,hA⟩ := R.vertex_incident x
  exact mem_iUnion₂.mpr ⟨A.val,(R.tree_edge_iff U hA).mpr hx,R.pos_mem_ends hA⟩

theorem tree_vertices_interior :
    R.treeVertices U ∩ interior (rectangle a) =
      (fun x : R.InteriorVertex => x.val) '' {x | Sum.inl x ∈ U.supp} := by
  ext x
  constructor
  · rintro ⟨hx,hi⟩
    obtain ⟨A,hA,hx'⟩ := mem_iUnion₂.mp hx
    let y : R.InteriorVertex := ⟨x,mem_iUnion₂.mpr ⟨A,R.treeEdges_sub U hA,hx'⟩,hi⟩
    exact ⟨y,(R.tree_edge_iff U ((R.incident_iff ⟨A,R.treeEdges_sub U hA⟩ y).mpr hx')).mp hA,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨R.tree_vertex_mem U (.inl y) hy,y.property.2⟩

theorem tree_vertices_wall :
    R.treeVertices U ∩ frontier (rectangle a) = (fun l : R.Leaf => R.pos (.inr l)) '' R.treeLeaves U := by
  ext x
  constructor
  · rintro ⟨hx,hw⟩
    obtain ⟨A,hA,hx'⟩ := mem_iUnion₂.mp hx
    let B : ↥R.internal := ⟨A,R.treeEdges_sub U hA⟩
    let l : R.Leaf := ⟨B,x,hx',hw⟩
    exact ⟨l,(R.tree_edge_iff U ((R.leaf_incident_iff B l).mpr rfl)).mp hA,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨R.tree_vertex_mem U (.inr l) hl,l.2.property.2⟩

theorem tree_vertex_count :
    Nat.card U = (R.treeVertices U ∩ interior (rectangle a)).ncard + (R.treeLeaves U).ncard := by
  let X := {x : R.InteriorVertex | Sum.inl x ∈ U.supp}
  let Y := R.treeLeaves U
  have eq : U.supp = (Sum.inl '' X) ∪ (Sum.inr '' Y) := by
    ext x
    cases x <;> simp [X,Y,treeLeaves]
  have hd : Disjoint (Sum.inl '' X) (Sum.inr '' Y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,h⟩
    cases h
  rw [← U.ncard_supp,eq,ncard_union_eq hd,Sum.inl_injective.injOn.ncard_image,
    Sum.inr_injective.injOn.ncard_image,R.tree_vertices_interior,
    Subtype.coe_injective.injOn.ncard_image]


theorem tree_edge_count (hwall : R.WallContact) :
    (R.treeEdges U).card + 1 = Nat.card U := by
  let S := {A : ↥R.internal | A.val ∈ R.treeEdges U}
  let f : Sym2 U → Sym2 R.Vertex := Sym2.map Subtype.val
  have h₁ : (fun A : ↥R.internal => A.val) '' S = (R.treeEdges U : Set Arc) := by
    ext A
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨⟨A,R.treeEdges_sub U h⟩,h,rfl⟩⟩
  have h₂ : f '' U.toSimpleGraph.edgeSet = R.edge '' S := by
    ext e
    constructor
    · rintro ⟨e,he,rfl⟩
      induction e with
      | mk x y =>
        have h : R.forest.Adj x.val y.val := (U.toSimpleGraph.mem_edgeSet).mp he
        obtain ⟨A,ha⟩ := (R.forest_adj _ _).mp h
        have hax : x.val ∈ R.edge A := ha.symm ▸ Sym2.mem_mk_left _ _
        exact ⟨A,(R.tree_edge_iff U hax).mpr x.property,ha⟩
    · rintro ⟨A,hA,rfl⟩
      obtain ⟨h₁,h₂⟩ := R.treeEnds U A hA
      exact ⟨s(⟨R.first A,h₁⟩,⟨R.last A,h₂⟩),
        (U.toSimpleGraph.mem_edgeSet).mpr ((R.forest_adj _ _).mpr ⟨A,rfl⟩),rfl⟩
  have h := (R.forest_acyclic hwall).isTree_connectedComponent U |>.ncard_edgeSet_add_one
  have e₁ := congrArg Set.ncard h₁
  rw [Subtype.coe_injective.injOn.ncard_image,ncard_coe_finset] at e₁
  have e₂ := congrArg Set.ncard h₂
  have hf : Function.Injective f := Sym2.map.injective Subtype.coe_injective
  rw [hf.injOn.ncard_image,(R.edge_injective hwall).injOn.ncard_image] at e₂
  rw [e₂,e₁] at h
  exact h

theorem tree_mem_edge (x : U) : ∃ y : U, U.toSimpleGraph.Adj x y := by
  obtain ⟨A,hA⟩ := R.vertex_incident x.val
  have h := (R.tree_edge_iff U hA).mpr x.property
  obtain ⟨h₁,h₂⟩ := R.treeEnds U A h
  have hadj := (R.forest_adj _ _).mpr ⟨A,rfl⟩
  rcases Sym2.mem_iff.mp hA with e|e
  · exact ⟨⟨R.last A,h₂⟩,show R.forest.Adj x.val (R.last A) from e.symm ▸ hadj⟩
  · exact ⟨⟨R.first A,h₁⟩,show R.forest.Adj x.val (R.first A) from e.symm ▸ hadj.symm⟩

theorem tree_leaves_lower (hwall : R.WallContact) : 2 ≤ (R.treeLeaves U).ncard := by
  let _ := Fintype.ofFinite R.Vertex
  have htree := (R.forest_acyclic hwall).isTree_connectedComponent U
  have hnt : Nontrivial U := by
    obtain ⟨x⟩ := htree.connected.nonempty
    obtain ⟨y,hy⟩ := R.tree_mem_edge U x
    exact ⟨x,y,hy.ne⟩
  have hleaf (x : U) (hx : U.toSimpleGraph.degree x = 1) :
      ∃ l ∈ R.treeLeaves U, x.val = Sum.inr l := by
    have hs : R.forest.neighborSet x.val ⊆ U.supp := fun _ h =>
      (U.mem_supp_congr_adj h).mp x.property
    have hdeg := degree_induce_of_neighborSet_subset (v := x) hs
    change U.toSimpleGraph.degree x = R.forest.degree x.val at hdeg
    rw [hdeg,← ncard_neighborSet] at hx
    cases he : x.val with
    | inl y =>
      rw [he,R.interior_valence hwall] at hx
      exact False.elim (by have := R.degree_lower y.property; omega)
    | inr y => exact ⟨y,show Sum.inr y ∈ U.supp from he ▸ x.property,rfl⟩
  obtain ⟨x,y,hne,hx,hy⟩ := htree.exists_ne_and_degree_eq_one
  obtain ⟨l,hl,he⟩ := hleaf x hx
  obtain ⟨m,hm,he'⟩ := hleaf y hy
  have h : l ≠ m := fun e => hne (Subtype.ext (he.trans ((congrArg Sum.inr e).trans he'.symm)))
  exact (ncard_pair h).ge.trans (ncard_le_ncard (insert_subset hl (singleton_subset_iff.mpr hm)))


theorem tree_support : R.treeGraph U ⊆ R.G :=
  union_subset R.walls (iUnion₂_subset fun A ha => R.trace_sub ⟨A,R.treeEdges_sub U ha⟩)

theorem tree_closed : IsClosed (R.treeGraph U) :=
  isClosed_frontier.union ((R.treeEdges U).finite_toSet.isClosed_biUnion fun A _ => A.compact.isClosed)

theorem tree_trace (A : Arc) (h : A ∈ R.treeEdges U) : A.trace ⊆ R.treeGraph U :=
  (subset_iUnion₂ (s := fun B _ => B.trace) A h).trans subset_union_right

theorem tree_vertices_sub : R.treeVertices U ⊆ R.treeGraph U := by
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
  exact R.tree_trace U A hA (A.trace_eq.symm ▸ Or.inr hx)

theorem tree_path {x y : R.Vertex} (hx : x ∈ U.supp) (p : R.forest.Walk x y) :
    JoinedIn (R.treeGraph U) (R.pos x) (R.pos y) := by
  induction p with
  | nil => exact JoinedIn.refl (R.tree_vertices_sub U (R.tree_vertex_mem U _ hx))
  | @cons x y z h p ih =>
    obtain ⟨A,hA⟩ := (R.forest_adj _ _).mp h
    have h₁ : x ∈ R.edge A := hA.symm ▸ Sym2.mem_mk_left _ _
    have h₂ : y ∈ R.edge A := hA.symm ▸ Sym2.mem_mk_right _ _
    have hsub := R.tree_trace U _ ((R.tree_edge_iff U h₁).mpr hx)
    have he := (A.val.pathConnected.joinedIn (R.pos x) (A.val.trace_eq.symm ▸ Or.inr
      (R.pos_mem_ends h₁)) (R.pos y) (A.val.trace_eq.symm ▸ Or.inr (R.pos_mem_ends h₂))).mono hsub
    exact he.trans (ih ((U.mem_supp_congr_adj h).mp hx))

theorem tree_connected (hwall : R.WallContact) : IsPathConnected (R.treeGraph U) := by
  obtain ⟨l,hl⟩ := (ncard_pos (toFinite _)).mp (show 0 < (R.treeLeaves U).ncard from
    (show 0 < 2 by decide).trans_le (R.tree_leaves_lower U hwall))
  have hw : R.pos (.inr l) ∈ frontier (rectangle a) := l.2.property.2
  obtain ⟨B,_,hB⟩ := wall_cycle D.width
  have hp : IsPathConnected (frontier (rectangle a)) := hB ▸ B.pathConnected
  refine ⟨R.pos (.inr l),Or.inl hw,?_⟩
  rintro x (hx|hx)
  · exact (hp.joinedIn _ hw _ hx).mono subset_union_left
  · obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
    let C : ↥R.internal := ⟨A,R.treeEdges_sub U hA⟩
    have hy := (R.treeEdges_mem U C).mp hA
    have h : R.forest.Reachable (.inr l) (R.first C) :=
      ConnectedComponent.eq.mp ((U.mem_supp_iff _).mp hl |>.trans ((U.mem_supp_iff _).mp hy).symm)
    obtain ⟨p⟩ := h
    have hj := R.tree_path U hl p
    rw [R.pos_first] at hj
    exact hj.trans ((A.pathConnected.joinedIn _ ⟨A.l,left_mem_Icc.mpr A.lt.le,rfl⟩ _ hx).mono
      (R.tree_trace U A hA))

theorem tree_face_count (hwall : R.WallContact) :
    (innerFaces a (R.treeGraph U)).ncard = (R.treeLeaves U).ncard := by
  let V := R.treeVertices U
  let H := R.treeGraph U
  have hv : V.Finite := (R.treeEdges U).finite_toSet.biUnion
    (fun A _ => (finite_singleton _).insert _)
  have hsub : V ⊆ H := R.tree_vertices_sub U
  have hne : (V ∩ frontier (rectangle a)).Nonempty := by
    rw [R.tree_vertices_wall]
    exact ((ncard_pos (toFinite _)).mp (show 0 < (R.treeLeaves U).ncard from
      (show 0 < 2 by decide).trans_le (R.tree_leaves_lower U hwall))).image _
  have hd : ∀ A ∈ R.treeEdges U, Disjoint A.core (frontier (rectangle a) ∪ V) := by
    intro A hA
    rw [Set.disjoint_left]
    rintro x hx (hw|hv')
    · exact hw.2 (R.core_interior ⟨A,R.treeEdges_sub U hA⟩ hx)
    obtain ⟨B,hB,hx'⟩ := mem_iUnion₂.mp hv'
    by_cases e : A = B
    · subst B
      obtain ⟨s,hss,rfl⟩ := hx
      rcases hx' with hx'|hx'
      · exact hss.1.ne' (A.inj (Ioo_subset_Ico_self hss) (left_mem_Ico.mpr A.lt) hx')
      · exact A.last s hss hx'
    · exact Set.disjoint_left.mp (R.disjoint (R.subset (R.treeEdges_sub U hA))
        (R.subset (R.treeEdges_sub U hB)) e) hx (B.trace_eq.symm ▸ Or.inr hx')
  have he := D.euler_count hv ((hsub.trans (R.tree_support U)).trans R.support) hne
    (R.treeEdges U) (fun A ha => ((R.tree_trace U A ha).trans (R.tree_support U)).trans R.support)
    (fun A ha _ hx => mem_iUnion₂.mpr ⟨A,ha,hx⟩) hd
    (fun A ha => R.core_interior ⟨A,R.treeEdges_sub U ha⟩)
    (fun A ha B hb hn => (R.disjoint (R.subset (R.treeEdges_sub U ha))
      (R.subset (R.treeEdges_sub U hb)) hn).mono_right (image_mono Ioo_subset_Icc_self))
  have he' : (frontier (rectangle a) ∪ V) ∪ ⋃ A ∈ R.treeEdges U, A.trace = H := by
    rw [union_assoc,union_comm V,← union_assoc]
    exact union_eq_self_of_subset_right hsub
  dsimp only at he
  rw [he'] at he
  have hcnt : pathCount V H = 1 := by
    have hp := R.tree_connected U hwall
    have eq : range (fun v : V => pathComponentIn H v.val) = {H} := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact Subset.antisymm pathComponentIn_subset (hp.subset_pathComponentIn (hsub v.property) subset_rfl)
      · rintro rfl
        obtain ⟨z,hz,_⟩ := hne
        exact ⟨⟨z,hz⟩,Subset.antisymm pathComponentIn_subset (hp.subset_pathComponentIn (hsub hz) subset_rfl)⟩
    rw [pathCount,eq,ncard_singleton]
  rw [hcnt,R.tree_edge_count U hwall,R.tree_vertex_count U] at he
  change (R.treeVertices U ∩ interior (rectangle a)).ncard + (R.treeLeaves U).ncard =
    (innerFaces a (R.treeGraph U)).ncard + (R.treeVertices U ∩ interior (rectangle a)).ncard at he
  omega


theorem tree_face_finite : (innerFaces a (R.treeGraph U)).Finite :=
  (D.reduced_faces_card ((R.tree_support U).trans R.support) (R.tree_closed U)).1

theorem tree_face_wall (hwall : R.WallContact)
    {E : Set Plane} (hE : E ∈ innerFaces a (R.treeGraph U)) :
    0 < μH[1] (frontier E ∩ frontier (rectangle a)) := by
  rw [D.reduced_faces ((R.tree_support U).trans R.support) (R.tree_closed U) R.marked] at hE
  obtain ⟨i,rfl⟩ := hE
  let F := connectedComponentIn (interior (rectangle a) \ R.G) (R.marks i)
  have hF : F ∈ innerFaces a R.G := by
    rw [D.reduced_faces R.support R.compact.isClosed R.marked]
    exact mem_range_self _
  have hsub := connectedComponentIn_mono (R.marks i)
    (sdiff_subset_sdiff_right (s := interior (rectangle a)) (R.tree_support U))
  refine (hwall F hF).trans_le (measure_mono ?_)
  rintro x ⟨hx,hw⟩
  exact ⟨⟨closure_mono hsub hx.1,fun h => hw.2
    ((connectedComponentIn_subset _ _ (interior_subset h)).1)⟩,hw⟩

private theorem interior_convex (a : ℝ) : Convex ℝ (interior (rectangle a)) := by
  have hf (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
  exact ((convex_halfSpace_ge (hf 0) 0).inter ((convex_halfSpace_le (hf 0) a).inter
    ((convex_halfSpace_ge (hf 1) 0).inter (convex_halfSpace_le (hf 1) 1)))).interior

/-- A wall point other than a leaf has a unique adjacent face. -/
theorem tree_wall_face {x : Plane} (hx : x ∈ frontier (rectangle a))
    (hn : x ∉ R.treeVertices U) :
    ∃! E, E ∈ innerFaces a (R.treeGraph U) ∧ x ∈ frontier E := by
  let H := R.treeGraph U
  let B := ⋃ A ∈ R.treeEdges U, A.trace
  have hc : IsClosed B := (R.treeEdges U).finite_toSet.isClosed_biUnion fun A _ => A.compact.isClosed
  have hx' : x ∉ B := by
    intro h
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp h
    rw [A.trace_eq] at hxA
    exact hn (mem_iUnion₂.mpr ⟨A,hA,hxA.resolve_left
      (fun h => hx.2 (R.core_interior ⟨A,R.treeEdges_sub U hA⟩ h))⟩)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hx'
  have h : x ∈ R.treeGraph U := Or.inl hx
  rw [← D.face_frontier_cover ((R.tree_support U).trans R.support) (R.tree_closed U)
    (show frontier (rectangle a) ⊆ R.treeGraph U from subset_union_left)] at h
  obtain ⟨E,hE,hxE⟩ := mem_iUnion₂.mp h
  refine ⟨E,⟨hE,hxE⟩,?_⟩
  rintro F ⟨hF,hxF⟩
  let T := Metric.ball x r ∩ interior (rectangle a)
  have hT : IsPreconnected T := ((convex_ball x r).inter (interior_convex a)).isPreconnected
  have hsub : T ⊆ interior (rectangle a) \ H := fun _ hz =>
    ⟨hz.2,fun h => h.elim (fun h => h.2 hz.2) (hball hz.1)⟩
  obtain ⟨p,hp,rfl⟩ := hF
  obtain ⟨q,hq,rfl⟩ := hE
  obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.mp hxF.1 r hr
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp hxE.1 r hr
  have hut : u ∈ T := ⟨Metric.mem_ball.mpr (by rw [_root_.dist_comm]; exact hu'),
    (connectedComponentIn_subset _ _ hu).1⟩
  have hvt : v ∈ T := ⟨Metric.mem_ball.mpr (by rw [_root_.dist_comm]; exact hv'),
    (connectedComponentIn_subset _ _ hv).1⟩
  exact (connectedComponentIn_eq hu).trans
    ((connectedComponentIn_eq (hT.subset_connectedComponentIn hut hsub hvt)).trans
      (connectedComponentIn_eq hv).symm)

theorem tree_interval_face {I : Set Plane} (hi : IsConnected I)
    (hw : I ⊆ frontier (rectangle a)) (hd : Disjoint I (R.treeVertices U)) :
    ∃ E ∈ innerFaces a (R.treeGraph U), I ⊆ frontier E := by
  let F := innerFaces a (R.treeGraph U)
  obtain ⟨x,hx⟩ := hi.nonempty
  obtain ⟨E,⟨hE,hxE⟩,_⟩ := R.tree_wall_face U (hw hx) (Set.disjoint_left.mp hd hx)
  let K := ⋃ B ∈ F \ {E}, frontier B
  have hc : IsClosed K := (R.tree_face_finite U).sdiff.isClosed_biUnion fun _ _ => isClosed_frontier
  have hsub : I ⊆ frontier E ∪ K := by
    intro y hy
    obtain ⟨B,⟨hB,hyB⟩,_⟩ := R.tree_wall_face U (hw hy) (Set.disjoint_left.mp hd hy)
    by_cases e : B = E
    · exact Or.inl (e ▸ hyB)
    · exact Or.inr (mem_iUnion₂.mpr ⟨B,⟨hB,e⟩,hyB⟩)
  refine ⟨E,hE,?_⟩
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hzE,hzK⟩ := isPreconnected_closed_iff.mp hi.isPreconnected _ _
    isClosed_frontier hc hsub ⟨x,hx,hxE⟩ ⟨y,hy,(hsub hy).resolve_left hn⟩
  obtain ⟨B,hB,hzB⟩ := mem_iUnion₂.mp hzK
  obtain ⟨_,_,hu⟩ := R.tree_wall_face U (hw hz) (Set.disjoint_left.mp hd hz)
  exact hB.2 ((hu B ⟨hB.1,hzB⟩).trans (hu E ⟨hE,hzE⟩).symm)


/-- Distinct vertices of the same tree have distinct planar positions,
including distinct wall leaves. -/
theorem tree_pos_injective (hwall : R.WallContact) : InjOn R.pos U.supp := by
  intro x hx y hy he
  have hxy : R.forest.Reachable x y :=
    ConnectedComponent.eq.mp (((U.mem_supp_iff _).mp hx).trans ((U.mem_supp_iff _).mp hy).symm)
  obtain ⟨p,hp⟩ := hxy.exists_isPath
  cases p with
  | nil => rfl
  | @cons x z y h p =>
    obtain ⟨A,hA⟩ := (R.forest_adj _ _).mp h
    have hsub : ∀ e ∈ p.edges, e ∈ (R.forest.deleteEdges {R.edge A}).edgeSet := by
      intro e he'
      have hn : e ≠ R.edge A := by
        intro e'
        have hnodup := hp.isTrail.edges_nodup
        rw [Walk.edges_cons,List.nodup_cons] at hnodup
        exact hnodup.1 (e'.trans hA ▸ he')
      induction e with
      | mk u v =>
        exact (SimpleGraph.mem_edgeSet _).mpr (deleteEdges_adj.mpr ⟨p.adj_of_mem_edges he',hn⟩)
    have hends : (R.first A = x ∧ R.last A = z) ∨ (R.first A = z ∧ R.last A = x) := by
      simpa [edge] using hA
    let q := p.transfer (R.forest.deleteEdges {R.edge A}) hsub
    have hn : ¬ q.Nil := by
      intro hnil
      have e := hnil.eq
      have eq : R.pos x = R.pos z := he.trans (congrArg R.pos e.symm)
      have he' : R.pos (R.first A) = R.pos (R.last A) := by
        rcases hends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · rw [h₁,h₂]; exact eq
        · rw [h₁,h₂]; exact eq.symm
      rw [R.pos_first,R.pos_last] at he'
      exact (R.cycles A.val (R.subset A.property)).1 he'
    have hj := R.walk_joined A q hn
    rw [← he] at hj
    apply (R.no_return hwall A).elim
    rw [← R.pos_first,← R.pos_last]
    rcases hends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact hj.symm
    · rw [h₁,h₂]; exact hj

/-- If a family of connected wall intervals covers the walls away from
the leaves, the interval-to-face map is a bijection whenever the family
has exactly one interval per leaf. -/
theorem interval_faces (hwall : R.WallContact) {ι : Type*} [Finite ι] (I : ι → Set Plane)
    (hi : ∀ i, IsConnected (I i)) (hw : ∀ i, I i ⊆ frontier (rectangle a))
    (hd : ∀ i, Disjoint (I i) (R.treeVertices U))
    (hcover : frontier (rectangle a) \ R.treeVertices U ⊆ ⋃ i, I i)
    (hcard : Nat.card ι = (R.treeLeaves U).ncard) :
    ∃ F : ι → Set Plane, Function.Injective F ∧
      ∀ i, F i ∈ innerFaces a (R.treeGraph U) ∧ I i ⊆ frontier (F i) := by
  choose F hF hs using fun i => R.tree_interval_face U (hi i) (hw i) (hd i)
  have eq : range F = innerFaces a (R.treeGraph U) := by
    refine Subset.antisymm (range_subset_iff.mpr hF) ?_
    intro E hE
    have hv : (R.treeVertices U).Finite := (R.treeEdges U).finite_toSet.biUnion
      fun _ _ => (finite_singleton _).insert _
    let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
    have hn : ¬ frontier E ∩ frontier (rectangle a) ⊆ R.treeVertices U := fun h =>
      (R.tree_face_wall U hwall hE).ne' (measure_mono_null h (hv.measure_zero _))
    obtain ⟨x,⟨hx,hx'⟩,hx''⟩ := not_subset.mp hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨hx',hx''⟩)
    obtain ⟨_,_,hu⟩ := R.tree_wall_face U hx' hx''
    exact ⟨i,(hu _ ⟨hF i,hs i hi⟩).trans (hu E ⟨hE,hx⟩).symm⟩
  have hinj : InjOn F univ := injOn_of_ncard_image_eq
    (by rw [image_univ,eq,R.tree_face_count U hwall,ncard_univ,hcard])
  exact ⟨F,fun _ _ e => hinj (mem_univ _) (mem_univ _) e,fun i => ⟨hF i,hs i⟩⟩

end
end Ritangle2020.ReducedGraph
