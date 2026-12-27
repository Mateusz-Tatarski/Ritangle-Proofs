module

public import Ritangle2020.Degrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-! Forests of internal edges. Duplicate a wall vertex once per incident
edge, so each wall incidence becomes a distinct leaf. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory Excursions
open scoped Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

/-- The condition under which the graph is a forest of cuts. -/
def WallContact : Prop :=
  ∀ F ∈ innerFaces a R.G, 0 < μH[1] (frontier F ∩ frontier (rectangle a))

theorem core_interior (A : ↥R.internal) : A.val.core ⊆ interior (rectangle a) :=
  (R.paths A).1 ▸ (R.arms A).core_sub.trans inter_subset_right

theorem trace_sub (A : ↥R.internal) : A.val.trace ⊆ R.G :=
  R.cover.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A.val (R.subset A.property)

/-- Any closed subset of the graph meeting the walls only at finitely many
points has no bounded complementary component inside the rectangle. -/
private theorem no_inner_component (hwall : R.WallContact) {H : Set Plane}
    (hc : IsClosed H) (hs : H ⊆ R.G) (hf : (H ∩ frontier (rectangle a)).Finite)
    {x : Plane} (hx : x ∉ H) (hr : connectedComponentIn Hᶜ x ⊆ rectangle a) : False := by
  let U := connectedComponentIn Hᶜ x
  have ho : IsOpen U := hc.isOpen_compl.connectedComponentIn
  have hn : ¬ U ⊆ R.G := fun h =>
    (ho.measure_pos volume ⟨x,mem_connectedComponentIn hx⟩).ne'
      (measure_mono_null (h.trans R.support) D.support_area_zero)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hi : y ∈ interior (rectangle a) \ R.G := ⟨interior_maximal hr ho hy,hy'⟩
  let F := connectedComponentIn (interior (rectangle a) \ R.G) y
  have hsub : F ⊆ U := by
    rw [show U = connectedComponentIn Hᶜ y from connectedComponentIn_eq hy]
    exact connectedComponentIn_mono _ (fun z hz h => hz.2 (hs h))
  have h : frontier F ∩ frontier (rectangle a) ⊆ H ∩ frontier (rectangle a) := by
    rintro z ⟨hz,hz'⟩
    have hcl : z ∈ closure U := closure_mono hsub hz.1
    have hz'' := closure_component_subset_union hc x hcl
    exact ⟨hz''.resolve_left (fun hy => hz'.2 (interior_maximal hr ho hy)),hz'⟩
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  exact (hwall F ⟨y,hi,rfl⟩).ne' (measure_mono_null h (hf.measure_zero _))

/-- An internal edge cannot have a return path formed by the other internal
edges, even allowing the path to pass through wall vertices. -/
theorem no_return (hwall : R.WallContact) (A : ↥R.internal) :
    ¬ JoinedIn (⋃ B ∈ R.internal.erase A.val, B.trace) (A.val.γ A.val.l) (A.val.γ A.val.r) := by
  let H := ⋃ B ∈ R.internal.erase A.val, B.trace
  have hc : IsClosed H := (R.internal.erase A.val).finite_toSet.isClosed_biUnion
    (fun B _ => B.compact.isClosed)
  have hdis : Disjoint A.val.core H := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨B,hB,hx'⟩ := mem_iUnion₂.mp hy
    obtain ⟨hBA,hB'⟩ := Finset.mem_erase.mp hB
    exact disjoint_left.mp (R.disjoint (R.subset A.property) (R.subset hB') hBA.symm) hx hx'
  obtain ⟨T⟩ := A.val.transverse hc hdis
  intro hj
  have hn := T.separates hj
  obtain ⟨hp,hq⟩ := T.avoids_ends
  let K := H ∪ A.val.trace
  have hs : K ⊆ R.G := union_subset (iUnion₂_subset fun B hB =>
    R.trace_sub ⟨B,(Finset.mem_erase.mp hB).2⟩) (R.trace_sub A)
  have hr := hs.trans R.asDissection.contained
  have hf : (K ∩ frontier (rectangle a)).Finite := by
    apply R.vertices_finite.subset
    rintro z ⟨hz,hw⟩
    obtain ⟨B,hB,hz⟩ : ∃ B ∈ R.internal, z ∈ B.trace := by
      rcases hz with hz|hz
      · obtain ⟨B,hB,hz⟩ := mem_iUnion₂.mp hz
        exact ⟨B,(Finset.mem_erase.mp hB).2,hz⟩
      · exact ⟨A.val,A.property,hz⟩
    rw [B.trace_eq] at hz
    exact mem_iUnion₂.mpr ⟨B,hB,hz.resolve_left (fun h => hw.2 (R.core_interior ⟨B,hB⟩ h))⟩
  have hc' := hc.union A.val.compact.isClosed
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ connectedComponentIn Kᶜ T.p ⊆ rectangle a from
    R.no_inner_component hwall hc' hs hf hp)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬ connectedComponentIn Kᶜ T.q ⊆ rectangle a from
    R.no_inner_component hwall hc' hs hf hq)
  have hxy := (exterior_preconnected a).subset_connectedComponentIn hx'
    (compl_subset_compl.mpr hr) hy'
  exact hn (by rw [connectedComponentIn_eq hx,connectedComponentIn_eq hxy,← connectedComponentIn_eq hy]
               exact mem_connectedComponentIn hq)


/-- Wall contacts are labelled by the incident arc. Interior vertices
retain their original identity. -/
abbrev InteriorVertex := ↥(R.vertices ∩ interior (rectangle a))
abbrev Leaf := Σ A : ↥R.internal, ↥(A.val.ends ∩ frontier (rectangle a))
abbrev Vertex := R.InteriorVertex ⊕ R.Leaf

instance : Finite R.InteriorVertex := R.vertices_finite.inter_of_left _
instance : Finite R.Leaf := by
  have : ∀ A : ↥R.internal, Finite ↥(A.val.ends ∩ frontier (rectangle a)) :=
    fun _ => ((finite_singleton _).insert _).inter_of_left _
  infer_instance

def pos : R.Vertex → Plane
  | .inl x => x.val
  | .inr x => x.2.val

def tip (A : ↥R.internal) (x : Plane) (hx : x ∈ A.val.ends) : R.Vertex :=
  if h : x ∈ interior (rectangle a) then
    .inl ⟨x,mem_iUnion₂.mpr ⟨A.val,A.property,hx⟩,h⟩
  else
    .inr ⟨A,x,hx,subset_closure (R.asDissection.contained
      (R.trace_sub A (A.val.trace_eq.symm ▸ Or.inr hx))),h⟩

theorem pos_tip (A : ↥R.internal) (x : Plane) (hx : x ∈ A.val.ends) :
    R.pos (R.tip A x hx) = x := by
  unfold tip
  split <;> rfl

def first (A : ↥R.internal) := R.tip A (A.val.γ A.val.l) (Or.inl rfl)
def last (A : ↥R.internal) := R.tip A (A.val.γ A.val.r) (Or.inr rfl)
def edge (A : ↥R.internal) : Sym2 R.Vertex := s(R.first A,R.last A)
def forest : SimpleGraph R.Vertex := SimpleGraph.fromEdgeSet (range R.edge)

theorem pos_first (A : ↥R.internal) : R.pos (R.first A) = A.val.γ A.val.l :=
  R.pos_tip A _ _

theorem pos_last (A : ↥R.internal) : R.pos (R.last A) = A.val.γ A.val.r :=
  R.pos_tip A _ _

theorem first_ne_last (A : ↥R.internal) : R.first A ≠ R.last A :=
  fun e => (R.cycles A.val (R.subset A.property)).1
    ((R.pos_first A).symm.trans ((congrArg R.pos e).trans (R.pos_last A)))

theorem forest_adj (u v : R.Vertex) :
    R.forest.Adj u v ↔ ∃ A, R.edge A = s(u,v) := by
  rw [forest,SimpleGraph.fromEdgeSet_adj]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨A,hA⟩ := h
  rintro rfl
  exact R.first_ne_last A (by simp [edge] at hA; exact hA.1.trans hA.2.symm)

theorem forest_edges : R.forest.edgeSet = range R.edge := by
  ext e
  induction e with
  | mk u v => exact (SimpleGraph.mem_edgeSet R.forest).trans (R.forest_adj u v)

theorem pos_mem_ends {A : ↥R.internal} {u : R.Vertex} (h : u ∈ R.edge A) :
    R.pos u ∈ A.val.ends := by
  rw [edge,Sym2.mem_iff] at h
  rcases h with rfl|rfl
  · exact Or.inl (R.pos_tip _ _ _)
  · exact Or.inr (R.pos_tip _ _ _)

theorem edge_injective (hwall : R.WallContact) : Function.Injective R.edge := by
  intro A B e
  by_contra hn
  have h₁ : A.val.γ A.val.l ∈ B.val.ends := by
    have h := R.pos_mem_ends (A := B) (u := R.first A) (e ▸ Sym2.mem_mk_left _ _)
    rw [← R.pos_first A]; exact h
  have h₂ : A.val.γ A.val.r ∈ B.val.ends := by
    have h := R.pos_mem_ends (A := B) (u := R.last A) (e ▸ Sym2.mem_mk_right _ _)
    rw [← R.pos_last A]; exact h
  apply R.no_return hwall A
  apply (B.val.pathConnected.joinedIn _ (B.val.trace_eq.symm ▸ Or.inr h₁)
    _ (B.val.trace_eq.symm ▸ Or.inr h₂)).mono
  exact subset_iUnion₂ (s := fun C _ => C.trace) B.val
    (Finset.mem_erase.mpr ⟨fun e => hn (Subtype.ext e.symm),B.property⟩)

/-- A combinatorial walk avoiding an edge projects to a path in the union
of the other internal traces. -/
theorem walk_joined {u v : R.Vertex} (A : ↥R.internal)
    (w : (R.forest.deleteEdges {R.edge A}).Walk u v) (hw : ¬w.Nil) :
    JoinedIn (⋃ B ∈ R.internal.erase A.val, B.trace) (R.pos u) (R.pos v) := by
  induction w with
  | nil => exact (hw (by simp)).elim
  | @cons u v z h w ih =>
    obtain ⟨h₁,h₂⟩ := SimpleGraph.deleteEdges_adj.mp h
    obtain ⟨B,hB⟩ := (R.forest_adj u v).mp h₁
    have hn : B.val ≠ A.val := fun e => h₂ (hB.symm.trans (congrArg R.edge (Subtype.ext e)))
    have hx := R.pos_mem_ends (A := B) (u := u) (hB.symm ▸ Sym2.mem_mk_left _ _)
    have hy := R.pos_mem_ends (A := B) (u := v) (hB.symm ▸ Sym2.mem_mk_right _ _)
    have hj := (B.val.pathConnected.joinedIn (R.pos u) (B.val.trace_eq.symm ▸ Or.inr hx)
      (R.pos v) (B.val.trace_eq.symm ▸ Or.inr hy)).mono
        (subset_iUnion₂ (s := fun C _ => C.trace) B.val (Finset.mem_erase.mpr ⟨hn,B.property⟩))
    cases w with
    | nil => exact hj
    | cons => exact hj.trans (ih (by simp))

theorem forest_acyclic (hwall : R.WallContact) : R.forest.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  obtain ⟨A,ha⟩ := (R.forest_adj u v).mp h
  rw [← ha,edge,SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hw : ¬w.Nil := fun h => R.first_ne_last A h.eq
  have hj := R.walk_joined A w hw
  exact R.no_return hwall A (by rw [← R.pos_first A,← R.pos_last A]; exact hj)


theorem forest_edge_count (hwall : R.WallContact) :
    R.forest.edgeSet.ncard = R.internal.card := by
  rw [R.forest_edges,ncard_range_of_injective (R.edge_injective hwall),
    Nat.card_eq_fintype_card,Fintype.card_coe]

theorem incident_iff (A : ↥R.internal) (x : R.InteriorVertex) :
    Sum.inl x ∈ R.edge A ↔ x.val ∈ A.val.ends := by
  refine ⟨R.pos_mem_ends,fun h => ?_⟩
  rw [edge,Sym2.mem_iff]
  rcases h with h|h
  · left
    change x.val = A.val.γ A.val.l at h
    simp [first,tip,← h,x.property.2]
  · right
    change x.val = A.val.γ A.val.r at h
    simp [last,tip,← h,x.property.2]

theorem leaf_incident_iff (A : ↥R.internal) (x : R.Leaf) :
    Sum.inr x ∈ R.edge A ↔ x.1 = A := by
  obtain ⟨B,x,hx,hw⟩ := x
  rw [edge,Sym2.mem_iff]
  constructor
  · rintro (e|e)
    · unfold first tip at e
      split at e
      · cases e
      · exact congrArg Sigma.fst (Sum.inr.inj e)
    · unfold last tip at e
      split at e
      · cases e
      · exact congrArg Sigma.fst (Sum.inr.inj e)
  · intro e
    change B = A at e
    subst B
    have he : R.tip A x hx = Sum.inr ⟨A,x,hx,hw⟩ := by rw [tip,dite_eq_right hw.2]
    rcases hx with hx|hx
    · left
      change x = A.val.γ A.val.l at hx
      subst x
      exact he.symm
    · right
      change x = A.val.γ A.val.r at hx
      subst x
      exact he.symm

theorem incidence_image (u : R.Vertex) :
    R.forest.incidenceSet u = R.edge '' {A | u ∈ R.edge A} := by
  ext e
  rw [SimpleGraph.incidenceSet,R.forest_edges]
  constructor
  · rintro ⟨⟨A,rfl⟩,h⟩
    exact ⟨A,h,rfl⟩
  · rintro ⟨A,h,rfl⟩
    exact ⟨mem_range_self _,h⟩

theorem forest_leaf_degree (x : R.Leaf) :
    (R.forest.incidenceSet (.inr x)).ncard = 1 := by
  rw [R.incidence_image,show {A | Sum.inr x ∈ R.edge A} = {x.1} by
    ext A; exact (R.leaf_incident_iff A x).trans eq_comm,image_singleton,ncard_singleton]

theorem forest_interior_degree (hwall : R.WallContact) (x : R.InteriorVertex) :
    (R.forest.incidenceSet (.inl x)).ncard = R.degree x.val := by
  rw [R.incidence_image,(R.edge_injective hwall).injOn.ncard_image]
  let S := R.internal.filter (fun A => x.val ∈ A.ends)
  have h : (fun A : ↥R.internal => A.val) '' {A | Sum.inl x ∈ R.edge A} = (S : Set Arc) := by
    ext A
    constructor
    · rintro ⟨B,hB,rfl⟩
      exact Finset.mem_filter.mpr ⟨B.property,(R.incident_iff B x).mp hB⟩
    · intro h
      obtain ⟨hA,hx⟩ := Finset.mem_filter.mp h
      exact ⟨⟨A,hA⟩,(R.incident_iff _ x).mpr hx,rfl⟩
  rw [← Subtype.coe_injective.injOn.ncard_image,h,ncard_coe_finset]
  simp [S,degree,Finset.sum_boole]

theorem forest_component_count (hwall : R.WallContact) :
    Nat.card R.Leaf = Nat.card R.forest.ConnectedComponent + 3 := by
  have h := (R.forest_acyclic hwall).ncard_edgeSet_add_card_connectedComponent
  rw [R.forest_edge_count hwall] at h
  change _ = Nat.card (R.InteriorVertex ⊕ R.Leaf) at h
  rw [Nat.card_sum] at h
  have h' := (R.edge_count.resolve_left (fun ⟨F,hF,h⟩ => (hwall F hF).ne' h)).2.1
  change R.internal.card = Nat.card R.InteriorVertex + 3 at h'
  omega


theorem forest_component_pos (hwall : R.WallContact) :
    0 < Nat.card R.forest.ConnectedComponent := by
  have h := (R.edge_count.resolve_left (fun ⟨F,hF,h⟩ => (hwall F hF).ne' h)).2.1
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0 < R.internal.card by omega)
  let _ : Nonempty R.Vertex := ⟨R.first ⟨A,hA⟩⟩
  exact Nat.card_pos

/-- Total branching excess above degree two, plus the number of trees,
equals three for a four-face dissection. -/
theorem forest_balance (hwall : R.WallContact) :
    (∑ x ∈ (R.vertices_finite.inter_of_left (interior (rectangle a))).toFinset,
      (R.degree x - 2)) + Nat.card R.forest.ConnectedComponent = 3 := by
  let _ := Fintype.ofFinite R.InteriorVertex
  let _ := Fintype.ofFinite R.Leaf
  let U := (R.vertices_finite.inter_of_left (interior (rectangle a))).toFinset
  have hs := R.forest.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type,SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,
    R.forest_edge_count hwall] at hs
  have h₁ : ∑ x : R.InteriorVertex, R.forest.degree (.inl x) = ∑ x ∈ U, R.degree x := by
    simp_rw [← SimpleGraph.ncard_incidenceSet,R.forest_interior_degree hwall]
    exact (Finset.sum_subtype U (fun x => (R.vertices_finite.inter_of_left _).mem_toFinset) R.degree).symm
  have h₂ : ∑ x : R.Leaf, R.forest.degree (.inr x) = Nat.card R.Leaf := by
    simp_rw [← SimpleGraph.ncard_incidenceSet,R.forest_leaf_degree]
    simp [Nat.card_eq_fintype_card]
  rw [h₁,h₂,R.forest_component_count hwall] at hs
  change (∑ x ∈ U, R.degree x) + (Nat.card R.forest.ConnectedComponent + 3) = 2 * R.internal.card at hs
  have h := (R.edge_count.resolve_left (fun ⟨F,hF,h⟩ => (hwall F hF).ne' h)).2.1
  change R.internal.card = (R.vertices ∩ interior (rectangle a)).ncard + 3 at h
  rw [ncard_eq_toFinset_card _ (R.vertices_finite.inter_of_left _)] at h
  change R.internal.card = U.card + 3 at h
  change (∑ x ∈ U, (R.degree x - 2)) + _ = _
  rw [Finset.sum_tsub_distrib _ (fun x hx =>
    R.degree_lower ((R.vertices_finite.inter_of_left _).mem_toFinset.mp hx)),
    Finset.sum_const,smul_eq_mul]
  change (∑ x ∈ U, R.degree x) - U.card * 2 + Nat.card R.forest.ConnectedComponent = 3
  have hl : U.card * 2 ≤ ∑ x ∈ U, R.degree x := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hx => R.degree_lower
      ((R.vertices_finite.inter_of_left _).mem_toFinset.mp hx)
  omega

theorem forest_component_bound (hwall : R.WallContact) :
    Nat.card R.forest.ConnectedComponent ≤ 3 ∧ Nat.card R.Leaf ≤ 6 := by
  have h := R.forest_balance hwall
  have h' := R.forest_component_count hwall
  omega


/-- Branching data after suppressing vertices of degree two. -/
inductive ForestType : Prop where
  | three_paths (hc : Nat.card R.forest.ConnectedComponent = 3)
      (h : ∀ x : R.InteriorVertex, R.degree x.val = 2)
  | path_tripod (hc : Nat.card R.forest.ConnectedComponent = 2)
      (x : R.InteriorVertex) (hx : R.degree x.val = 3)
      (h : ∀ y : R.InteriorVertex, y ≠ x → R.degree y.val = 2)
  | four_star (hc : Nat.card R.forest.ConnectedComponent = 1)
      (x : R.InteriorVertex) (hx : R.degree x.val = 4)
      (h : ∀ y : R.InteriorVertex, y ≠ x → R.degree y.val = 2)
  | double_tripod (hc : Nat.card R.forest.ConnectedComponent = 1)
      (x y : R.InteriorVertex) (hne : x ≠ y)
      (hx : R.degree x.val = 3) (hy : R.degree y.val = 3)
      (h : ∀ z : R.InteriorVertex, z ≠ x → z ≠ y → R.degree z.val = 2)

theorem forest_type (hwall : R.WallContact) : R.ForestType := by
  let _ := Fintype.ofFinite R.InteriorVertex
  let f := fun x : R.InteriorVertex => R.degree x.val - 2
  have hs : (∑ x, f x) + Nat.card R.forest.ConnectedComponent = 3 := by
    have h := R.forest_balance hwall
    rw [Finset.sum_subtype _ (fun _ => (R.vertices_finite.inter_of_left _).mem_toFinset)] at h
    exact h
  have hp := R.forest_component_pos hwall
  have hd (x : R.InteriorVertex) : 2 ≤ R.degree x.val := R.degree_lower x.property
  have hdeg (x : R.InteriorVertex) : R.degree x.val = f x + 2 := by
    unfold f
    exact (Nat.sub_add_cancel (hd x)).symm
  by_cases h : ∀ x, f x = 0
  · simp [h] at hs
    exact .three_paths hs (fun x => by rw [hdeg,h])
  push Not at h
  obtain ⟨x,hx⟩ := h
  by_cases h : ∀ y, y ≠ x → f y = 0
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun y _ => h y)] at hs
    have hd' (y : R.InteriorVertex) (hy : y ≠ x) : R.degree y.val = 2 := by
      rw [hdeg,h y hy]
    by_cases h' : f x = 1
    · exact .path_tripod (by omega) x (by rw [hdeg]; omega) hd'
    · exact .four_star (by omega) x (by rw [hdeg]; omega) hd'
  push Not at h
  obtain ⟨y,hyx,hy⟩ := h
  have hpair : f x + f y ≤ ∑ z, f z := by
    rw [← Finset.sum_pair hyx.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine .double_tripod (by omega) x y hyx.symm (by rw [hdeg]; omega)
    (by rw [hdeg]; omega) ?_
  intro z hzx hzy
  have htriple : f z + (f x + f y) ≤ ∑ w, f w := by
    rw [← Finset.sum_pair hyx.symm,← Finset.sum_insert (show z ∉ ({x,y} : Finset _) by simp [hzx,hzy])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [hdeg]
  omega

end
end Ritangle2020.ReducedGraph

namespace SimpleGraph
open Set Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A maximal simple path through vertices of degree two. -/
structure Chain (G : SimpleGraph V) where
  u : V
  v : V
  walk : G.Walk u v
  path : walk.IsPath
  ne : u ≠ v
  left : (G.neighborSet u).ncard ≠ 2
  right : (G.neighborSet v).ncard ≠ 2
  middle : ∀ x ∈ walk.support, x ≠ u → x ≠ v → (G.neighborSet x).ncard = 2


/-- Extend a nonempty path at the initial end, stopping at the first
vertex whose degree is not two. -/
private theorem extend_left [Finite V] (ha : G.IsAcyclic) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : u ≠ v)
    (hm : ∀ x ∈ p.support, x ≠ u → x ≠ v → (G.neighborSet x).ncard = 2) :
    ∃ w : V, ∃ q : G.Walk w v, q.IsPath ∧ w ≠ v ∧ (G.neighborSet w).ncard ≠ 2 ∧
      (∀ x ∈ q.support, x ≠ w → x ≠ v → (G.neighborSet x).ncard = 2) ∧
      p.edgeSet ⊆ q.edgeSet := by
  by_cases h : (G.neighborSet u).ncard = 2
  · obtain ⟨z,hz,hz'⟩ : ∃ z, G.Adj u z ∧ z ≠ p.snd := by
      by_contra! hn
      have hsub : G.neighborSet u ⊆ {p.snd} := fun z hz => hn z hz
      have hle := ncard_le_ncard hsub (finite_singleton _)
      rw [h,ncard_singleton] at hle
      omega
    have hz'' : z ∉ p.support := fun hmem => hz' (ha.eq_snd_of_adj_start hp hz hmem)
    let q := p.cons hz.symm
    have hq : q.IsPath := hp.cons hz''
    have hm' : ∀ x ∈ q.support, x ≠ z → x ≠ v → (G.neighborSet x).ncard = 2 := by
      intro x hx hx' hx''
      have hx₁ : x ∈ p.support := (List.mem_cons.mp hx).resolve_left hx'
      by_cases e : x = u
      · exact e.symm ▸ h
      exact hm x hx₁ e hx''
    obtain ⟨w,q',hq',h₁,h₂,h₃,h₄⟩ := extend_left ha q hq
      (fun e => hz'' (e.symm ▸ p.end_mem_support)) hm'
    exact ⟨w,q',hq',h₁,h₂,h₃,Subset.trans (fun _ he => List.mem_cons_of_mem _ he) h₄⟩
  · exact ⟨u,p,hp,hne,h,hm,subset_rfl⟩
termination_by Nat.card V - p.length
decreasing_by
  have hl := hq.length_lt_natCard
  rw [show q.length = p.length + 1 from rfl] at hl
  change Nat.card V - (p.length + 1) < Nat.card V - p.length
  omega

/-- Every edge in a finite forest belongs to a maximal chain. -/
theorem IsAcyclic.exists_chain [Finite V] (ha : G.IsAcyclic) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ c : Chain G, e ∈ c.walk.edgeSet := by
  induction e with
  | mk u v =>
    have hadj := (G.mem_edgeSet).mp he
    let p := Walk.cons hadj Walk.nil
    have hp : p.IsPath := (cons_isPath_iff _ _).mpr ⟨IsPath.nil,by simpa using hadj.ne⟩
    obtain ⟨w,q,hq,hne,hleft,hm,hsub⟩ := extend_left ha p hp hadj.ne
      (by simp [p])
    obtain ⟨w',r,hr,hne',hright,hm',hsub'⟩ := extend_left ha q.reverse hq.reverse
      hne.symm (fun x hx hx' hx'' => hm x (by simpa using hx) hx'' hx')
    refine ⟨⟨w',w,r,hr,hne',hright,hleft,hm'⟩,hsub' ?_⟩
    have h : s(u,v) ∈ q.edges := hsub (by simp [p])
    simpa [edgeSet] using h


/-- At an internal vertex of a chain the two incident edges of the
walk exhaust all incident edges of the ambient graph. -/
theorem Chain.continue_edge [Finite V] (c : Chain G) {x y : V}
    (hx : x ∈ c.walk.support) (hdeg : (G.neighborSet x).ncard = 2)
    (hxy : G.Adj x y) : s(x,y) ∈ c.walk.edgeSet := by
  have h₁ : c.u ≠ x := fun h => c.left (h.symm ▸ hdeg)
  have h₂ : x ≠ c.v := fun h => c.right (h ▸ hdeg)
  obtain ⟨p,q,hp,hq,he⟩ := c.path.mem_support_iff_exists_append.mp hx
  have hp' : ¬p.Nil := not_nil_of_ne h₁
  have hq' : ¬q.Nil := not_nil_of_ne h₂
  have h₃ : p.penultimate ≠ q.snd := by
    have e : (p.append q).IsPath := he ▸ c.path
    have hp₁ := p.snd_mem_support_of_mem_edges (hp.mk_end_mem_edges_iff.mpr ⟨rfl,hp'⟩)
    have hq₁ := q.snd_mem_support_of_mem_edges (hq.mk_start_mem_edges_iff.mpr ⟨rfl,hq'⟩)
    exact e.ne_of_mem_support_of_append (q.adj_snd hq').ne' hp₁ hq₁
  have hs : ({p.penultimate,q.snd} : Set V) ⊆ G.neighborSet x := by
    rintro z (rfl|rfl)
    · exact (p.adj_penultimate hp').symm
    · exact q.adj_snd hq'
  have he' := eq_of_subset_of_ncard_le hs (by rw [hdeg,ncard_pair h₃]) (toFinite _)
  have hy : y ∈ ({p.penultimate,q.snd} : Set V) := he'.symm ▸ hxy
  rw [he,edgeSet_append]
  rcases hy with rfl|rfl
  · exact Or.inl (hp.mk_end_mem_edges_iff.mpr ⟨rfl,hp'⟩)
  · exact Or.inr (hq.mk_start_mem_edges_iff.mpr ⟨rfl,hq'⟩)

/-- If one edge of a path through degree-two vertices belongs to a chain,
every edge lies on that chain. -/
theorem Chain.absorb [Finite V] (c : Chain G) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath)
    (hm : ∀ x ∈ p.support, x ≠ u → x ≠ v → (G.neighborSet x).ncard = 2)
    (he : ∃ e ∈ p.edgeSet, e ∈ c.walk.edgeSet) : p.edgeSet ⊆ c.walk.edgeSet := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [edgeSet_cons] at he ⊢
    by_cases hn : p.Nil
    · cases p with
      | nil =>
        obtain ⟨e,he,he'⟩ := he
        simp at he
        subst e
        simpa using he'
      | cons => simp at hn
    have hp' := (cons_isPath_iff _ _).mp hp
    have hne : w ≠ v := fun e => by subst v; exact hn (isPath_iff_nil.mp hp'.1)
    have hw : (G.neighborSet w).ncard = 2 :=
      hm w (List.mem_cons_of_mem _ p.start_mem_support) h.ne' hne
    have hm' : ∀ x ∈ p.support, x ≠ w → x ≠ v → (G.neighborSet x).ncard = 2 :=
      fun x hx _ hx' => hm x (List.mem_cons_of_mem _ hx) (fun e => hp'.2 (e ▸ hx)) hx'
    obtain ⟨e,he,he'⟩ := he
    rcases he with rfl|he
    · have hw' := c.walk.snd_mem_support_of_mem_edges he'
      have hs : s(w,p.snd) ∈ c.walk.edgeSet := c.continue_edge hw' hw (p.adj_snd hn)
      exact insert_subset he' (ih hp'.1 hm' ⟨_,mk_start_snd_mem_edges hn,hs⟩)
    · have hs := ih hp'.1 hm' ⟨_,he,he'⟩
      have hw' := c.walk.fst_mem_support_of_mem_edges (hs (mk_start_snd_mem_edges hn))
      have h₁ := c.continue_edge hw' hw h.symm
      exact insert_subset (Sym2.eq_swap ▸ h₁) hs

theorem Chain.edgeSet_eq [Finite V] (c d : Chain G)
    (h : (c.walk.edgeSet ∩ d.walk.edgeSet).Nonempty) : c.walk.edgeSet = d.walk.edgeSet := by
  obtain ⟨e,h₁,h₂⟩ := h
  exact Subset.antisymm (d.absorb c.walk c.path c.middle ⟨e,h₁,h₂⟩)
    (c.absorb d.walk d.path d.middle ⟨e,h₂,h₁⟩)



/-- Select one orientation for each maximal chain. The finite family
partitions the edges and meets only at terminal vertices. -/
theorem IsAcyclic.chain_partition [Finite V] (ha : G.IsAcyclic) :
    ∃ P : Finset (Chain G), (∀ e ∈ G.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet) ∧
      (P : Set (Chain G)).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet) := by
  classical
  let f := fun c : Chain G => c.walk.edgeSet
  have hf : (range f).Finite := toFinite _
  choose g hg using fun s : range f => s.property
  let P := (finite_range g).toFinset
  refine ⟨P,?_,?_⟩
  · intro e he
    obtain ⟨c,hc⟩ := ha.exists_chain he
    let s : range f := ⟨f c,mem_range_self c⟩
    exact ⟨g s,(finite_range g).mem_toFinset.mpr (mem_range_self _),
      by change e ∈ f (g s); rw [hg]; exact hc⟩
  · intro c hc d hd hne
    obtain ⟨s,rfl⟩ := (finite_range g).mem_toFinset.mp hc
    obtain ⟨t,rfl⟩ := (finite_range g).mem_toFinset.mp hd
    rw [Set.disjoint_left]
    intro e he he'
    have h : f (g s) = f (g t) := (g s).edgeSet_eq (g t) ⟨e,he,he'⟩
    exact hne (congrArg g (Subtype.ext ((hg s).symm.trans (h.trans (hg t)))))

theorem Chain.meet_terminal [Finite V] {c d : Chain G} (hd : Disjoint c.walk.edgeSet d.walk.edgeSet)
    {x : V} (hx : x ∈ c.walk.support) (hx' : x ∈ d.walk.support) :
    (x = c.u ∨ x = c.v) ∧ (x = d.u ∨ x = d.v) := by
  have hn : (G.neighborSet x).ncard ≠ 2 := by
    intro h
    obtain ⟨e,he,he'⟩ := mem_support_iff_exists_mem_edges_of_not_nil
      (not_nil_of_ne c.ne) |>.mp hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp he'
    exact Set.disjoint_left.mp hd he (d.continue_edge hx' h (c.walk.adj_of_mem_edges he))
  exact ⟨or_iff_not_imp_left.mpr (fun h => by
    by_contra h'
    exact hn (c.middle _ hx h h')),or_iff_not_imp_left.mpr (fun h => by
    by_contra h'
    exact hn (d.middle _ hx' h h'))⟩


def Chain.internal (c : Chain G) : Set V :=
  {x | x ∈ c.walk.support ∧ (G.neighborSet x).ncard = 2}

theorem Chain.internal_card (c : Chain G) :
    c.internal.ncard + 1 = c.walk.edgeSet.ncard := by
  classical
  have he : c.internal = ({x | x ∈ c.walk.support} : Set V) \ {c.u,c.v} := by
    ext x
    refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,c.middle x h.1
      (fun e => h.2 (Or.inl e)) (fun e => h.2 (Or.inr e))⟩⟩
    rintro (rfl|rfl)
    · exact c.left h.2
    · exact c.right h.2
  have hs : ({x | x ∈ c.walk.support} : Set V).ncard = c.walk.length + 1 := by
    rw [← List.coe_toFinset, ncard_coe_finset, List.card_toFinset,
      c.path.support_nodup.dedup, length_support]
  have hsub : ({c.u,c.v} : Set V) ⊆ {x | x ∈ c.walk.support} := by
    rintro x (rfl|rfl)
    · exact c.walk.start_mem_support
    · exact c.walk.end_mem_support
  rw [he,ncard_sdiff hsub,hs,ncard_pair c.ne,
    c.path.isTrail.ncard_edgeSet]
  have h := not_nil_iff_lt_length.mp (not_nil_of_ne (p := c.walk) c.ne)
  omega

/-- Contraction removes one edge per suppressed vertex. -/
theorem chain_count [Finite V] (P : Finset (Chain G))
    (hc : ∀ e ∈ G.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set (Chain G)).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet)) :
    P.card + {x | (G.neighborSet x).ncard = 2}.ncard = G.edgeSet.ncard := by
  have he : G.edgeSet = ⋃ c ∈ P, c.walk.edgeSet := by
    ext e
    exact ⟨fun h => by obtain ⟨c,hc,he⟩ := hc e h; exact mem_iUnion₂.mpr ⟨c,hc,he⟩,fun h => by
      obtain ⟨c,_,he⟩ := mem_iUnion₂.mp h
      exact c.walk.edgeSet_subset_edgeSet he⟩
  have hi : {x | (G.neighborSet x).ncard = 2} = ⋃ c ∈ P, c.internal := by
    ext x
    constructor
    · intro hx
      have hn : (G.neighborSet x).Nonempty :=
        (ncard_pos (toFinite _)).mp (show 0 < (G.neighborSet x).ncard from
          (show (G.neighborSet x).ncard = 2 from hx).symm ▸ (by decide : 0 < 2))
      obtain ⟨y,hy⟩ := hn
      obtain ⟨c,hc,he⟩ := hc _ ((G.mem_edgeSet).mpr hy)
      exact mem_iUnion₂.mpr ⟨c,hc,c.walk.fst_mem_support_of_mem_edges he,hx⟩
    · intro hx
      obtain ⟨_,_,hx⟩ := mem_iUnion₂.mp hx
      exact hx.2
  have hpair : (P : Set (Chain G)).PairwiseDisjoint Chain.internal := by
    intro c h₁ d h₂ hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    rcases (Chain.meet_terminal (hd h₁ h₂ hne) hx.1 hx'.1).1 with h|h
    · exact c.left (h ▸ hx.2)
    · exact c.right (h ▸ hx.2)
  rw [he,hi]
  change P.card + (⋃ c ∈ (P : Set (Chain G)), c.internal).ncard =
    (⋃ c ∈ (P : Set (Chain G)), c.walk.edgeSet).ncard
  rw [P.finite_toSet.ncard_biUnion (fun c _ => c.walk.finite_edgeSet) hd,
    P.finite_toSet.ncard_biUnion (fun _ _ => toFinite _) hpair]
  simp only [finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet,show P.finite_toSet.toFinset = P by ext; simp]
  simp_rw [← Chain.internal_card]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,add_comm]

end SimpleGraph

namespace Ritangle2020.ReducedGraph
open Set
open scoped Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

def branches := {x : R.InteriorVertex | R.degree x.val ≠ 2}

theorem interior_valence (hwall : R.WallContact) (x : R.InteriorVertex) :
    (R.forest.neighborSet (.inl x)).ncard = R.degree x.val := by
  let _ := Fintype.ofFinite R.Vertex
  rw [SimpleGraph.ncard_neighborSet,← SimpleGraph.ncard_incidenceSet]
  exact R.forest_interior_degree hwall x

theorem leaf_valence (x : R.Leaf) :
    (R.forest.neighborSet (.inr x)).ncard = 1 := by
  let _ := Fintype.ofFinite R.Vertex
  rw [SimpleGraph.ncard_neighborSet,← SimpleGraph.ncard_incidenceSet]
  exact R.forest_leaf_degree x

theorem terminal_iff (hwall : R.WallContact) (x : R.Vertex) :
    (R.forest.neighborSet x).ncard ≠ 2 ↔
      (∃ y ∈ R.branches, x = Sum.inl y) ∨ (∃ y : R.Leaf, x = Sum.inr y) := by
  cases x with
  | inl x => simp [R.interior_valence hwall,branches]
  | inr x => simp [R.leaf_valence]

theorem chain_count_eq (hwall : R.WallContact) (P : Finset (SimpleGraph.Chain R.forest))
    (hc : ∀ e ∈ R.forest.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set (SimpleGraph.Chain R.forest)).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet)) :
    P.card = R.branches.ncard + 3 := by
  have h := SimpleGraph.chain_count P hc hd
  have eq : {x | (R.forest.neighborSet x).ncard = 2} =
      (Sum.inl : R.InteriorVertex → R.Vertex) '' R.branchesᶜ := by
    ext x
    cases x with
    | inl x => simp [R.interior_valence hwall,branches]
    | inr x => simp [R.leaf_valence]
  rw [eq,Sum.inl_injective.injOn.ncard_image,R.forest_edge_count hwall] at h
  have h' := (R.edge_count.resolve_left (fun ⟨F,hF,h⟩ => (hwall F hF).ne' h)).2.1
  change R.internal.card = Nat.card R.InteriorVertex + 3 at h'
  have h'' := ncard_add_ncard_compl R.branches
  omega

theorem branch_bound (hwall : R.WallContact) : R.branches.ncard ≤ 2 := by
  cases R.forest_type hwall with
  | three_paths _ hd =>
    have eq : R.branches = ∅ := by ext x; simp [branches,hd]
    rw [eq,ncard_empty]
    decide
  | path_tripod _ x _ hd | four_star _ x _ hd =>
    have hs : R.branches ⊆ {x} := fun y hy => by
      by_contra h
      exact hy (hd y h)
    exact (ncard_le_ncard hs (finite_singleton _)).trans (by simp)
  | double_tripod _ x y hne _ _ hd =>
    have hs : R.branches ⊆ {x,y} := fun z hz => by
      by_contra h
      exact hz (hd z (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))
    exact (ncard_le_ncard hs ((finite_singleton _).insert _)).trans (ncard_pair hne).le

theorem maximal_paths (hwall : R.WallContact) :
    ∃ P : Finset (SimpleGraph.Chain R.forest), P.card = R.branches.ncard + 3 ∧ P.card ≤ 5 ∧
      (∀ A : ↥R.internal, ∃ c ∈ P, R.edge A ∈ c.walk.edgeSet) ∧
      (P : Set (SimpleGraph.Chain R.forest)).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet) := by
  obtain ⟨P,hc,hd⟩ := (R.forest_acyclic hwall).chain_partition
  have h := R.chain_count_eq hwall P hc hd
  exact ⟨P,h,by have := R.branch_bound hwall; omega,
    fun A => hc _ (R.forest_edges.symm ▸ mem_range_self A),hd⟩

end
end Ritangle2020.ReducedGraph

namespace SimpleGraph
open Set

variable {V : Type*} {G : SimpleGraph V}

def Chain.ends (c : Chain G) : Set V := {c.u,c.v}

theorem Chain.unique_edge (c : Chain G) {x y z : V} (hx : x ∈ c.ends)
    (hy : s(x,y) ∈ c.walk.edgeSet) (hz : s(x,z) ∈ c.walk.edgeSet) :
    y = z := by
  rcases hx with rfl|rfl
  · exact (c.path.eq_snd_of_mem_edges hy).trans (c.path.eq_snd_of_mem_edges hz).symm
  · exact (c.path.eq_penultimate_of_mem_edges hy).trans (c.path.eq_penultimate_of_mem_edges hz).symm

theorem Chain.edge_at_end (c : Chain G) {x : V} (hx : x ∈ c.ends) :
    ∃ y, s(x,y) ∈ c.walk.edgeSet := by
  have h := Walk.not_nil_of_ne (p := c.walk) c.ne
  rcases hx with rfl|rfl
  · exact ⟨_,c.path.mk_start_mem_edges_iff.mpr ⟨rfl,h⟩⟩
  · exact ⟨_,c.path.mk_end_mem_edges_iff.mpr ⟨rfl,h⟩⟩

theorem Chain.end_of_edge (c : Chain G) {x y : V} (hx : (G.neighborSet x).ncard ≠ 2)
    (he : s(x,y) ∈ c.walk.edgeSet) : x ∈ c.ends := by
  by_contra h
  exact hx (c.middle _ (c.walk.fst_mem_support_of_mem_edges he)
    (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))

/-- Each neighbor of a terminal belongs to exactly one incident chain. -/
theorem chain_incidence (P : Finset (Chain G))
    (hc : ∀ e ∈ G.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set (Chain G)).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    {x : V} (hx : (G.neighborSet x).ncard ≠ 2) :
    {c ∈ (P : Set (Chain G)) | x ∈ c.ends}.ncard = (G.neighborSet x).ncard := by
  choose f hf hmem using fun y : G.neighborSet x => hc _ ((G.mem_edgeSet).mpr y.property)
  have hinj : Function.Injective f := by
    intro y z e
    apply Subtype.ext
    exact (f y).unique_edge ((f y).end_of_edge hx (hmem y)) (hmem y) (e.symm ▸ hmem z)
  have eq : {c ∈ (P : Set (Chain G)) | x ∈ c.ends} = range f := by
    ext c
    constructor
    · rintro ⟨hc',hx'⟩
      obtain ⟨y,hy⟩ := c.edge_at_end hx'
      let v : G.neighborSet x := ⟨y,c.walk.adj_of_mem_edges hy⟩
      exact ⟨v,by
        by_contra h
        exact Set.disjoint_left.mp (hd (hf v) hc' h) (hmem v) hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨hf y,(f y).end_of_edge hx (hmem y)⟩
  rw [eq,ncard_range_of_injective hinj]
  rfl

/-- Two distinct chains in the partition cannot share both endpoints. -/
theorem Chain.ends_injective (ha : G.IsAcyclic) (c d : Chain G) (h : c.ends = d.ends) :
    c.walk.edgeSet = d.walk.edgeSet := by
  have h₁ : c.u ∈ d.ends := h ▸ (show c.u ∈ c.ends from Or.inl rfl)
  have h₂ : c.v ∈ d.ends := h ▸ (show c.v ∈ c.ends from Or.inr rfl)
  rcases h₁ with hu|hu <;> rcases h₂ with hv|hv
  · exact (c.ne (hu.trans hv.symm)).elim
  · have eq : c.walk = d.walk.copy hu.symm hv.symm :=
      Subtype.mk.inj ((ha.subsingleton_path _ _).elim ⟨c.walk,c.path⟩
        ⟨_,by simp [Walk.isPath_def,d.path.support_nodup]⟩)
    rw [eq]
    simp
  · have eq : c.walk = d.walk.reverse.copy hu.symm hv.symm :=
      Subtype.mk.inj ((ha.subsingleton_path _ _).elim ⟨c.walk,c.path⟩
        ⟨_,by simp [Walk.isPath_def,d.path.support_nodup]⟩)
    rw [eq]
    simp
  · exact (c.ne (hu.trans hv.symm)).elim

end SimpleGraph

namespace Ritangle2020.ReducedGraph
open Set SimpleGraph
open scoped Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

abbrev Path := SimpleGraph.Chain R.forest

def between_leaves (c : R.Path) : Prop := ∃ x y : R.Leaf, c.ends = {Sum.inr x,Sum.inr y}

def from_branch (x : R.InteriorVertex) (c : R.Path) : Prop :=
  ∃ y : R.Leaf, c.ends = {Sum.inl x,Sum.inr y}

def incident (P : Finset R.Path) (x : R.InteriorVertex) : Set R.Path :=
  {c ∈ (P : Set R.Path) | Sum.inl x ∈ c.ends}

/-- The actual incidences of the maximal paths. In the last case the
two branch vertices are joined by a unique path and each has two paths
to leaves. -/
inductive ChainType (P : Finset R.Path) : Prop where
  | three_paths (hc : P.card = 3) (h : ∀ c ∈ P, R.between_leaves c)
  | path_tripod (hc : P.card = 4) (x : R.InteriorVertex) (c : R.Path)
      (hm : c ∈ P) (hp : R.between_leaves c)
      (h : ∀ d ∈ P, d ≠ c → R.from_branch x d)
  | four_star (hc : P.card = 4) (x : R.InteriorVertex) (h : ∀ c ∈ P, R.from_branch x c)
  | double_tripod (hc : P.card = 5) (x y : R.InteriorVertex) (hne : x ≠ y) (c : R.Path)
      (hm : c ∈ P) (hp : c.ends = {Sum.inl x,Sum.inl y})
      (h : ∀ d ∈ P, d ≠ c → R.from_branch x d ∨ R.from_branch y d)
      (hx : {d ∈ (P : Set R.Path) | R.from_branch x d}.ncard = 2)
      (hy : {d ∈ (P : Set R.Path) | R.from_branch y d}.ncard = 2)

private theorem classify_endpoints (hwall : R.WallContact) (c : R.Path) :
    R.between_leaves c ∨ (∃ x ∈ R.branches, R.from_branch x c) ∨
      ∃ x ∈ R.branches, ∃ y ∈ R.branches, x ≠ y ∧ c.ends = {Sum.inl x,Sum.inl y} := by
  rcases (R.terminal_iff hwall c.u).mp c.left with ⟨x,hx,ex⟩|⟨x,ex⟩ <;>
    rcases (R.terminal_iff hwall c.v).mp c.right with ⟨y,hy,ey⟩|⟨y,ey⟩
  · exact Or.inr (Or.inr ⟨x,hx,y,hy,fun h => c.ne (ex.trans
      ((congrArg Sum.inl h).trans ey.symm)),by rw [Chain.ends,ex,ey]⟩)
  · exact Or.inr (Or.inl ⟨x,hx,y,by rw [Chain.ends,ex,ey]⟩)
  · exact Or.inr (Or.inl ⟨y,hy,x,by rw [Chain.ends,ex,ey,pair_comm]⟩)
  · exact Or.inl ⟨x,y,by rw [Chain.ends,ex,ey]⟩

private theorem single_branch (hwall : R.WallContact) {x : R.InteriorVertex}
    (hb : R.branches = {x}) (c : R.Path) :
    R.between_leaves c ∨ R.from_branch x c := by
  rcases R.classify_endpoints hwall c with h|⟨y,hy,h⟩|⟨y,hy,z,hz,hne,_⟩
  · exact Or.inl h
  · rw [hb] at hy
    exact Or.inr (hy ▸ h)
  · rw [hb] at hy hz
    exact (hne (hy.trans hz.symm)).elim

private theorem distinct_ends (hwall : R.WallContact) {P : Finset R.Path}
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    {c d : R.Path} (hc : c ∈ P) (hd' : d ∈ P) (he : c.ends = d.ends) : c = d := by
  by_contra h
  obtain ⟨y,hy⟩ := c.edge_at_end (show c.u ∈ c.ends from Or.inl rfl)
  have h' := Chain.ends_injective (R.forest_acyclic hwall) c d he
  exact Set.disjoint_left.mp (hd hc hd' h) hy (h' ▸ hy)

private theorem double_branch (hwall : R.WallContact) {P : Finset R.Path}
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    {x y : R.InteriorVertex} (hb : R.branches = {x,y})
    {c : R.Path} (hc : c ∈ P) (he : c.ends = {Sum.inl x,Sum.inl y})
    {d : R.Path} (hd' : d ∈ P) (hn : d ≠ c) :
    R.between_leaves d ∨ R.from_branch x d ∨ R.from_branch y d := by
  rcases R.classify_endpoints hwall d with h|⟨z,hz,h⟩|⟨z,hz,w,hw,hn',h⟩
  · exact Or.inl h
  · rw [hb] at hz
    rcases hz with rfl|rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [hb] at hz hw
    apply (hn (R.distinct_ends hwall hd hd' hc (h.trans ?_))).elim
    rw [he]
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hn' rfl).elim
    · rfl
    · exact pair_comm _ _
    · exact (hn' rfl).elim

theorem incidence_count (hwall : R.WallContact) (P : Finset R.Path)
    (hc : ∀ e ∈ R.forest.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    (x : R.InteriorVertex) (hx : x ∈ R.branches) :
    (R.incident P x).ncard = R.degree x.val := by
  have h := SimpleGraph.chain_incidence P hc hd
    (show (R.forest.neighborSet (.inl x)).ncard ≠ 2 by rw [R.interior_valence hwall]; exact hx)
  rw [R.interior_valence hwall] at h
  exact h

theorem incidence_finite (P : Finset R.Path) (x : R.InteriorVertex) : (R.incident P x).Finite :=
  P.finite_toSet.subset fun _ h => h.1

theorem from_branch_mem {x : R.InteriorVertex} {c : R.Path}
    (h : R.from_branch x c) : Sum.inl x ∈ c.ends := by
  obtain ⟨_,e⟩ := h
  rw [e]
  exact Or.inl rfl

theorem leaf_pair_not_branch (x : R.InteriorVertex) {c : R.Path}
    (h : R.between_leaves c) : Sum.inl x ∉ c.ends := by
  obtain ⟨_,_,e⟩ := h
  rw [e]
  simp

theorem from_branch_other {x y : R.InteriorVertex} (hne : x ≠ y) {c : R.Path}
    (h : R.from_branch y c) : Sum.inl x ∉ c.ends := by
  obtain ⟨_,e⟩ := h
  rw [e]
  simp [hne]


private theorem remaining_arms (P : Finset R.Path) {x : R.InteriorVertex}
    {c : R.Path} (hc : c ∈ R.incident P x) (hx : (R.incident P x).ncard = 3)
    (h : ∀ d ∈ P, d ≠ c → Sum.inl x ∈ d.ends → R.from_branch x d)
    (hn : ¬ R.from_branch x c) :
    {d ∈ (P : Set R.Path) | R.from_branch x d}.ncard = 2 := by
  have eq : {d ∈ (P : Set R.Path) | R.from_branch x d} = R.incident P x \ {c} := by
    ext d
    exact ⟨fun hd => ⟨⟨hd.1,R.from_branch_mem hd.2⟩,fun e => hn (e ▸ hd.2)⟩,
      fun hd => ⟨hd.1.1,h d hd.1.1 hd.2 hd.1.2⟩⟩
  rw [eq,ncard_sdiff (singleton_subset_iff.mpr hc),hx,ncard_singleton]

private theorem two_branches (hwall : R.WallContact) (P : Finset R.Path)
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    (hcount : P.card = 5) {x y : R.InteriorVertex} (hne : x ≠ y) (hb : R.branches = {x,y})
    (hX : (R.incident P x).ncard = 3) (hY : (R.incident P y).ncard = 3) :
    R.ChainType P := by
  let X := R.incident P x
  let Y := R.incident P y
  have h₁ := ncard_inter_add_ncard_union X Y (R.incidence_finite P x) (R.incidence_finite P y)
  have hsub : X ∪ Y ⊆ (P : Set R.Path) := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have h₂ := ncard_le_ncard hsub P.finite_toSet
  rw [ncard_coe_finset,hcount] at h₂
  change X.ncard = 3 at hX
  change Y.ncard = 3 at hY
  obtain ⟨c,hcX,hcY⟩ := (ncard_pos ((R.incidence_finite P x).inter_of_left Y)).mp
    (show 0 < (X ∩ Y).ncard by omega)
  have hend (d : R.Path) (hdX : d ∈ X) (hdY : d ∈ Y) :
      d.ends = {Sum.inl x,Sum.inl y} := by
    have hsub : ({Sum.inl x,Sum.inl y} : Set R.Vertex) ⊆ d.ends :=
      fun _ h => h.elim (fun e => e.symm ▸ hdX.2) (fun e => e.symm ▸ hdY.2)
    exact (eq_of_subset_of_ncard_le hsub
      (by rw [Chain.ends,ncard_pair d.ne,ncard_pair (Sum.inl_injective.ne hne)]) (toFinite _)).symm
  have he := hend c hcX hcY
  have he' : X ∩ Y = {c} := by
    ext d
    exact ⟨fun h => R.distinct_ends hwall hd h.1.1 hcX.1
      ((hend d h.1 h.2).trans he.symm),fun e => e.symm ▸ (show c ∈ X ∩ Y from ⟨hcX,hcY⟩)⟩
  rw [he',ncard_singleton] at h₁
  have hu : X ∪ Y = (P : Set R.Path) := eq_of_subset_of_ncard_le hsub
    (by rw [ncard_coe_finset,hcount]; omega) P.finite_toSet
  have hother (d : R.Path) (hd' : d ∈ P) (hn : d ≠ c) :
      R.from_branch x d ∨ R.from_branch y d := by
    have hm : d ∈ X ∪ Y := hu.symm ▸ hd'
    exact (R.double_branch hwall hd hb hcX.1 he hd' hn).resolve_left
      (fun h => hm.elim (fun e => R.leaf_pair_not_branch x h e.2)
        (fun e => R.leaf_pair_not_branch y h e.2))
  exact .double_tripod hcount x y hne c hcX.1 he hother
    (R.remaining_arms P hcX hX (fun d hd' he' hm =>
      (hother d hd' he').resolve_right (fun h => R.from_branch_other hne h hm))
      (fun h => R.from_branch_other hne.symm h hcY.2))
    (R.remaining_arms P hcY hY (fun d hd' he' hm =>
      (hother d hd' he').resolve_left (fun h => R.from_branch_other hne.symm h hm))
      (fun h => R.from_branch_other hne h hcX.2))

theorem chain_type (hwall : R.WallContact) (P : Finset R.Path)
    (hc : ∀ e ∈ R.forest.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet)) :
    R.ChainType P := by
  have hcount := R.chain_count_eq hwall P hc hd
  have hinc := R.incidence_count hwall P hc hd
  have hsingle (x : R.InteriorVertex) (hx : R.degree x.val ≠ 2)
      (h : ∀ y : R.InteriorVertex, y ≠ x → R.degree y.val = 2) : R.branches = {x} := by
    ext y
    by_cases he : y = x
    · subst y; simp [branches,hx]
    · simp [branches,h y he,he]
  cases R.forest_type hwall with
  | three_paths _ h =>
    have hb : R.branches = ∅ := by ext x; simp [branches,h]
    rw [hb,ncard_empty] at hcount
    refine .three_paths hcount (fun c _ => ?_)
    rcases R.classify_endpoints hwall c with h|⟨x,hx,_⟩|⟨x,hx,_⟩
    · exact h
    all_goals rw [hb] at hx; exact hx.elim
  | path_tripod _ x hx h =>
    have hb := hsingle x (by omega) h
    rw [hb,ncard_singleton] at hcount
    have hi := hinc x (hb.symm ▸ mem_singleton x)
    rw [hx] at hi
    have hsub : R.incident P x ⊆ (P : Set R.Path) := fun _ h => h.1
    have hn : ((P : Set R.Path) \ R.incident P x).ncard = 1 := by
      rw [ncard_sdiff hsub (R.incidence_finite P x),ncard_coe_finset,hcount,hi]
    obtain ⟨c,hc'⟩ := ncard_eq_one.mp hn
    have hm := (show c ∈ (P : Set R.Path) \ R.incident P x from hc'.symm ▸ mem_singleton c)
    refine .path_tripod hcount x c hm.1 ?_ ?_
    · exact (R.single_branch hwall hb c).resolve_right
        (fun h => hm.2 ⟨hm.1,R.from_branch_mem h⟩)
    · intro d hd' hne
      exact (R.single_branch hwall hb d).resolve_left (fun h =>
        hne (show d ∈ ({c} : Set R.Path) from hc' ▸
          (show d ∈ (P : Set R.Path) \ R.incident P x from
            ⟨hd',fun e => R.leaf_pair_not_branch x h e.2⟩)))
  | four_star _ x hx h =>
    have hb := hsingle x (by omega) h
    rw [hb,ncard_singleton] at hcount
    have hi := hinc x (hb.symm ▸ mem_singleton x)
    have hsub : R.incident P x ⊆ (P : Set R.Path) := fun _ h => h.1
    have he := eq_of_subset_of_ncard_le hsub
      (by rw [ncard_coe_finset,hcount,hi,hx]) P.finite_toSet
    refine .four_star hcount x (fun c hc' => ?_)
    exact (R.single_branch hwall hb c).resolve_left
      (fun h => R.leaf_pair_not_branch x h (show c ∈ R.incident P x from he.symm ▸ hc').2)
  | double_tripod _ x y hne hx hy h =>
    have hb : R.branches = {x,y} := by
      ext z
      by_cases e : z = x
      · subst z; simp [branches,hx]
      by_cases e' : z = y
      · subst z; simp [branches,hy]
      · simp [branches,h z e e',e,e']
    rw [hb,ncard_pair hne] at hcount
    exact R.two_branches hwall P hd hcount hne hb
      ((hinc x (hb.symm ▸ Or.inl rfl)).trans hx) ((hinc y (hb.symm ▸ Or.inr rfl)).trans hy)

theorem classified_paths (hwall : R.WallContact) :
    ∃ P : Finset R.Path, R.ChainType P ∧
      (∀ A : ↥R.internal, ∃ c ∈ P, R.edge A ∈ c.walk.edgeSet) ∧
      (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet) := by
  obtain ⟨P,hc,hd⟩ := (R.forest_acyclic hwall).chain_partition
  exact ⟨P,R.chain_type hwall P hc hd,fun A => hc _ (R.forest_edges.symm ▸ mem_range_self A),hd⟩

end
end Ritangle2020.ReducedGraph
