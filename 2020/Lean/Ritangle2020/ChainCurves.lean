module

public import Ritangle2020.ForestPath
public import Ritangle2020.TreeFaces

@[expose] public section

/-! A maximal chain, with a choice of its direction, as a geometric arm. -/
namespace Ritangle2020.ReducedGraph
open Set SimpleGraph Excursions MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

theorem walkTrace_end {u v : R.Vertex} (p : R.forest.Walk u v) {z : Plane}
    (hz : z ∈ R.walkTrace p) (h : z ∉ interior (rectangle a)) :
    ∃ x ∈ p.support, z = R.pos x := by
  obtain ⟨A,hA,hz⟩ := mem_iUnion₂.mp hz
  rw [Arc.trace_eq] at hz
  rcases hz.resolve_left (fun e => h (R.core_interior A e)) with e|e
  · exact ⟨_,Walk.mem_support_of_mem_edges hA (Sym2.mem_mk_left _ _),e.trans (R.pos_first A).symm⟩
  · exact ⟨_,Walk.mem_support_of_mem_edges hA (Sym2.mem_mk_right _ _),e.trans (R.pos_last A).symm⟩

theorem walkTrace_tree (U : R.forest.ConnectedComponent) {u v : R.Vertex}
    (p : R.forest.Walk u v) (hu : u ∈ U.supp) :
    R.walkTrace p ⊆ ⋃ A ∈ R.treeEdges U, A.trace := by
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
  have hm := Walk.mem_support_of_mem_edges hA (Sym2.mem_mk_left _ _)
  have h := (U.mem_supp_iff _).mp hu
  have h' : R.first A ∈ U.supp := (U.mem_supp_iff _).mpr
    ((ConnectedComponent.eq.mpr (p.takeUntil _ hm).reachable).symm.trans h)
  exact mem_iUnion₂.mpr ⟨A.val,(R.treeEdges_mem U A).mpr h',hx⟩

theorem walkTrace_meet {u v x y : R.Vertex} (p : R.forest.Walk u v)
    (q : R.forest.Walk x y) (hd : Disjoint p.edgeSet q.edgeSet) {z : Plane}
    (hz : z ∈ R.walkTrace p) (hz' : z ∈ R.walkTrace q) :
    ∃ b ∈ p.support, ∃ c ∈ q.support, z = R.pos b ∧ z = R.pos c := by
  obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hz
  obtain ⟨B,hB,hy⟩ := mem_iUnion₂.mp hz'
  have hn : A.val ≠ B.val := by
    intro e
    exact disjoint_left.mp hd hA ((Subtype.ext e : A = B).symm ▸ hB)
  have hx' := hx
  have hy' := hy
  rw [Arc.trace_eq] at hx' hy'
  have h₁ := hx'.resolve_left (fun h => disjoint_left.mp
    (R.disjoint (R.subset A.property) (R.subset B.property) hn) h hy)
  have h₂ := hy'.resolve_left (fun h => disjoint_left.mp
    (R.disjoint (R.subset B.property) (R.subset A.property) hn.symm) h hx)
  have hv {s t : R.Vertex} (r : R.forest.Walk s t) (F : ↥R.internal)
      (h : R.edge F ∈ r.edges) (e : z ∈ F.val.ends) : ∃ l ∈ r.support, z = R.pos l := by
    rcases e with e|e
    · exact ⟨_,Walk.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _),e.trans (R.pos_first F).symm⟩
    · exact ⟨_,Walk.mem_support_of_mem_edges h (Sym2.mem_mk_right _ _),e.trans (R.pos_last F).symm⟩
  obtain ⟨b,hb,eb⟩ := hv p A hA h₁
  obtain ⟨c,hc,ec⟩ := hv q B hB h₂
  exact ⟨b,hb,c,hc,eb,ec⟩

theorem curve_core_inside (c : R.Path) (P : Curve) (htr : P.trace = R.walkTrace c.walk)
    (hs : P.start = R.pos c.u) (hf : P.finish = R.pos c.v)
    (hi : InjOn P.f (Icc 0 1)) : P.core ⊆ interior (rectangle a) := by
  rintro _ ⟨t,ht,rfl⟩
  by_contra hn
  obtain ⟨x,hx,he⟩ := R.walkTrace_end c.walk (htr ▸ (show P.f t ∈ P.trace from
    ⟨t,Ioo_subset_Icc_self ht,rfl⟩)) hn
  rcases x with x|x
  · exact hn (he.symm ▸ x.property.2)
  · by_cases h : Sum.inr x = c.u
    · rw [h,← hs] at he
      exact ht.1.ne' (hi (Ioo_subset_Icc_self ht) (by simp) he)
    by_cases h' : Sum.inr x = c.v
    · rw [h',← hf] at he
      exact ht.2.ne (hi (Ioo_subset_Icc_self ht) (by simp) he)
    have hk := c.middle _ hx h h'
    rw [R.leaf_valence] at hk
    omega


theorem walk_in_component (U : R.forest.ConnectedComponent)
    {x y : R.Vertex} (p : R.forest.Walk x y) (hx : x ∈ U.supp) {z : R.Vertex}
    (hz : z ∈ p.support) : z ∈ U.supp :=
  (U.mem_supp_iff _).mpr ((ConnectedComponent.eq.mpr (p.takeUntil z hz).reachable).symm.trans
    ((U.mem_supp_iff _).mp hx))

structure Route (U : R.forest.ConnectedComponent) (x y : R.Vertex) where
  P : Curve
  start : P.start = R.pos x
  finish : P.finish = R.pos y
  simple : InjOn P.f (Icc 0 1)
  inside : P.core ⊆ interior (rectangle a)
  trace : P.trace ⊆ R.treeGraph U

variable {R} {U : R.forest.ConnectedComponent} {x y z : R.Vertex}

def Route.rev (A : R.Route U x y) : R.Route U y x where
  P := A.P.reverse
  start := A.P.reverse_start.trans A.finish
  finish := A.P.reverse_finish.trans A.start
  simple := A.P.reverse_simple A.simple
  inside := by
    rintro _ ⟨t,ht,rfl⟩
    exact A.inside ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  trace := A.P.reverse_trace.symm ▸ A.trace

def Route.join (A : R.Route U x y) (B : R.Route U y z)
    (hy : R.pos y ∈ interior (rectangle a))
    (hd : A.P.trace ∩ B.P.trace ⊆ {R.pos y}) : R.Route U x z where
  P := A.P.glue B.P (A.finish.trans B.start.symm)
  start := by simp [A.start]
  finish := by simp [B.finish]
  simple := Curve.glue_simple _ A.simple B.simple (by rw [A.finish]; exact hd)
  inside := by
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_trichotomy t (1/2) with h|h|h
    · rw [Curve.glue_left _ _ h.le]
      exact A.inside ⟨_,⟨by linarith [ht.1],by linarith⟩,rfl⟩
    · rw [Curve.glue_left _ _ h.le, h,show 2*(1/2:ℝ)=1 by norm_num]
      change A.P.finish ∈ _
      rw [A.finish]; exact hy
    · rw [Curve.glue_right _ _ h.le]
      exact B.inside ⟨_,⟨by linarith,by linarith [ht.2]⟩,rfl⟩
  trace := by rw [Curve.glue_trace]; exact union_subset A.trace B.trace

structure ChainArm (U : R.forest.ConnectedComponent) (x y : R.Vertex) (c : R.Path)
    extends R.Route U x y where
  ends : c.ends = {x,y}
  mem : c.u ∈ U.supp
  trace_eq : P.trace = R.walkTrace c.walk
  length : P.length = R.walkLength c.walk

variable {c d : R.Path}

def ChainArm.rev (A : R.ChainArm U x y c) : R.ChainArm U y x c where
  toRoute := A.toRoute.rev
  ends := A.ends.trans (pair_comm _ _)
  mem := A.mem
  trace_eq := A.P.reverse_trace.trans A.trace_eq
  length := A.P.reverse_length.trans A.length

theorem chainArm_exists (hwall : R.WallContact) (hx : x ∈ U.supp)
    (he : c.ends = {x,y}) : Nonempty (R.ChainArm U x y c) := by
  obtain ⟨P,hs,hf,ht,hi,hl⟩ := R.walk_curve hwall c.walk c.path c.ne
  have ha : x ∈ c.ends := he.symm ▸ (show x ∈ ({x,y} : Set R.Vertex) from Or.inl rfl)
  have hb : y ∈ c.ends := he.symm ▸ (show y ∈ ({x,y} : Set R.Vertex) from Or.inr rfl)
  have hxy : x ≠ y := by
    intro e
    have hu : c.u ∈ ({x,y} : Set R.Vertex) := he ▸ (show c.u ∈ c.ends from Or.inl rfl)
    have hv : c.v ∈ ({x,y} : Set R.Vertex) := he ▸ (show c.v ∈ c.ends from Or.inr rfl)
    exact c.ne ((hu.elim id (·.trans e.symm)).trans (hv.elim id (·.trans e.symm)).symm)
  have hu : c.u ∈ U.supp := by
    rcases ha with h|h
    · exact h ▸ hx
    · exact R.walk_in_component U c.walk.reverse (h ▸ hx) (by simp)
  have A : R.ChainArm U c.u c.v c :=
    ⟨⟨P,hs,hf,hi,R.curve_core_inside c P ht hs hf hi,
      ht.symm ▸ (R.walkTrace_tree U c.walk hu).trans subset_union_right⟩,rfl,hu,ht,hl⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hxy rfl).elim
  · exact ⟨A⟩
  · exact ⟨A.rev⟩
  · exact (hxy rfl).elim

theorem ChainArm.meet (hwall : R.WallContact) {v : R.Vertex}
    (A : R.ChainArm U x y c) (B : R.ChainArm U z v d)
    (hd : Disjoint c.walk.edgeSet d.walk.edgeSet) :
    A.P.trace ∩ B.P.trace ⊆ R.pos '' (({x,y} : Set R.Vertex) ∩ {z,v}) := by
  rintro w ⟨h₁,h₂⟩
  rw [A.trace_eq] at h₁
  rw [B.trace_eq] at h₂
  obtain ⟨b,hb,b',hb',e,e'⟩ := R.walkTrace_meet c.walk d.walk hd h₁ h₂
  have h := R.tree_pos_injective U hwall (R.walk_in_component U c.walk A.mem hb)
    (R.walk_in_component U d.walk B.mem hb') (e.symm.trans e')
  subst b'
  have hm := Chain.meet_terminal hd hb hb'
  exact ⟨b,⟨A.ends ▸ (show b ∈ c.ends from hm.1),B.ends ▸ (show b ∈ d.ends from hm.2)⟩,e.symm⟩

theorem ChainArm.meet_at (hwall : R.WallContact) (A : R.ChainArm U x y c)
    (B : R.ChainArm U y z d) (hd : Disjoint c.walk.edgeSet d.walk.edgeSet)
    (hne : x ≠ z) : A.P.trace ∩ B.P.trace ⊆ {R.pos y} := by
  intro p hp
  obtain ⟨v,⟨hv,hv'⟩,rfl⟩ := A.meet hwall B hd hp
  rcases hv with rfl|rfl
  · exact hv'.elim (fun h => congrArg R.pos h) (fun h => (hne h).elim)
  · rfl

def ChainArm.two (hwall : R.WallContact) (A : R.ChainArm U x y c)
    (B : R.ChainArm U y z d) (hd : Disjoint c.walk.edgeSet d.walk.edgeSet)
    (hne : x ≠ z) (hy : R.pos y ∈ interior (rectangle a)) : R.Route U x z :=
  A.toRoute.join B.toRoute hy (A.meet_at hwall B hd hne)

def ChainArm.three (hwall : R.WallContact) {w : R.Vertex} {f : R.Path}
    (A : R.ChainArm U x y c) (B : R.ChainArm U y z d) (C : R.ChainArm U z w f)
    (hd : Disjoint c.walk.edgeSet d.walk.edgeSet)
    (hd' : Disjoint d.walk.edgeSet f.walk.edgeSet)
    (hd'' : Disjoint c.walk.edgeSet f.walk.edgeSet)
    (hne : x ≠ z) (hne' : y ≠ w) (hne'' : x ≠ w) (hy : R.pos y ∈ interior (rectangle a))
    (hz : R.pos z ∈ interior (rectangle a)) : R.Route U x w :=
  (A.two hwall B hd hne hy).join C.toRoute hz (by
    change (A.P.glue B.P (A.finish.trans B.start.symm)).trace ∩ C.P.trace ⊆ _
    rw [Curve.glue_trace,union_inter_distrib_right]
    apply union_subset _ (B.meet_at hwall C hd' hne')
    intro p hp
    obtain ⟨v,⟨hv,hv'⟩,rfl⟩ := A.meet hwall C hd'' hp
    rcases hv with rfl|rfl
    · exact hv'.elim (fun h => (hne h).elim) (fun h => (hne'' h).elim)
    · exact hv'.elim (fun h => congrArg R.pos h) (fun h => (hne' h).elim))

theorem chain_length_sum (M : Finset R.Path)
    (hc : ∀ A : ↥R.internal, ∃ c ∈ M, R.edge A ∈ c.walk.edgeSet)
    (hd : (M : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet)) :
    ∑ c ∈ M, R.walkLength c.walk = ∑ A : ↥R.internal, armLength (R.arms A).y (R.arms A).x := by
  unfold walkLength
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  obtain ⟨c,hm,hc⟩ := hc A
  rw [Finset.sum_eq_single_of_mem c hm]
  · exact ite_eq_left hc
  · exact fun d hm' hne => ite_eq_right (fun h => disjoint_left.mp (hd hm' hm hne) h hc)
