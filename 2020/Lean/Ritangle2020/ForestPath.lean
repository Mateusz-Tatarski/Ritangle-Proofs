module

public import Ritangle2020.Forest
public import Ritangle2020.PathIntegral

@[expose] public section

/-! Geometric realisation of a simple walk. The abstract wall leaves are
distinct even if different trees have the same wall contact. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory Excursions SimpleGraph
open scoped ENNReal Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

theorem positions_distinct (hwall : R.WallContact) {u v : R.Vertex}
    (p : R.forest.Walk u v) (hp : p.IsPath) (hne : u ≠ v) : R.pos u ≠ R.pos v := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons u w v h p =>
    obtain ⟨A,ha⟩ := (R.forest_adj u w).mp h
    have hA := (R.cycles A.val (R.subset A.property)).1
    have h₁ := R.pos_first A
    have h₂ := R.pos_last A
    have hno := (Walk.cons_isPath_iff _ _).mp hp
    have hnot : R.edge A ∉ p.edges := fun e =>
      hno.2 (Walk.mem_support_of_mem_edges e (ha.symm ▸ Sym2.mem_mk_left _ _))
    have hsub : ∀ e ∈ p.edges, e ∈ (R.forest.deleteEdges {R.edge A}).edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges]
      exact ⟨p.edges_subset_edgeSet he,fun h' => hnot (h' ▸ he)⟩
    intro e
    have hn : ¬p.Nil := by
      intro hnil
      have e' := e.trans (congrArg R.pos hnil.eq.symm)
      simp only [edge,Sym2.eq_iff] at ha
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hA (h₁.symm.trans (e'.trans h₂))
      · exact hA (h₁.symm.trans (e'.symm.trans h₂))
    have hJ := R.walk_joined A (p.transfer _ hsub) (fun h' => hn ((Walk.nil_transfer).mp h'))
    rw [← e] at hJ
    apply R.no_return hwall A
    rw [← h₁,← h₂]
    simp only [edge,Sym2.eq_iff] at ha
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hJ.symm
    · exact hJ

theorem support_injective (hwall : R.WallContact) {u v : R.Vertex}
    (p : R.forest.Walk u v) (_hp : p.IsPath) : InjOn R.pos {x | x ∈ p.support} := by
  intro x hx y hy h
  by_contra hn
  obtain ⟨q⟩ : R.forest.Reachable x y :=
    (p.takeUntil x hx).reverse.reachable.trans (p.takeUntil y hy).reachable
  have h' := R.positions_distinct hwall q.bypass q.bypass_isPath hn
  exact h' h


theorem edge_path (A : ↥R.internal) :
    ∃ P : Curve, P.start = R.pos (R.first A) ∧ P.finish = R.pos (R.last A) ∧
      P.trace = A.val.trace ∧ InjOn P.f (Icc 0 1) ∧
      P.length = armLength (R.arms A).y (R.arms A).x := by
  let B := A.val
  let f := fun t : ℝ => B.l + (B.r-B.l)*t
  have hm : MapsTo f (Icc 0 1) (Icc B.l B.r) := by
    intro t ht
    have h := sub_pos.mpr B.lt
    exact ⟨by unfold f; nlinarith [ht.1],by unfold f; nlinarith [ht.2]⟩
  have hl : LipschitzWith ⟨B.r-B.l,sub_nonneg.mpr B.lt.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change _ ≤ (B.r-B.l) * dist u v
    simp [f,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr B.lt)]
  obtain ⟨K,hK⟩ := B.lip
  let P : Curve := ⟨_,_,hK.comp hl.lipschitzOnWith hm⟩
  have hi : InjOn P.f (Icc 0 1) := by
    intro u hu v hv e
    have h := B.inj_closed (R.cycles A.val (R.subset A.property)).1 (hm hu) (hm hv) e
    exact mul_left_cancel₀ (sub_pos.mpr B.lt).ne' (add_left_cancel h)
  have ht : P.trace = B.trace := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨f t,hm ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      let u := (t-B.l)/(B.r-B.l)
      have hu : u ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr B.lt.le),
          (div_le_one (sub_pos.mpr B.lt)).mpr (sub_le_sub_right ht.2 _)⟩
      have h : f u = t := by
        unfold f u
        rw [mul_div_cancel₀ _ (sub_pos.mpr B.lt).ne',add_sub_cancel]
      exact ⟨u,hu,congrArg _ h⟩
  refine ⟨P,?_,?_,ht,hi,?_⟩
  · rw [R.pos_first]
    simp [P,Curve.start,f,B]
  · rw [R.pos_last]
    simp [P,Curve.finish,f,B]
  · let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
    rw [P.length_eq hi,ht,(R.arms A).length_eq,(R.paths A).1,B.trace_eq]
    have hz : μH[1] B.ends = 0 := ((finite_singleton _).insert _).measure_zero _
    exact congrArg ENNReal.toReal (le_antisymm ((measure_union_le _ _).trans (by rw [hz,add_zero]))
      (measure_mono subset_union_left))

variable {u v w : R.Vertex}

def walkTrace (p : R.forest.Walk u v) : Set Plane :=
  ⋃ A : ↥R.internal, ⋃ _ : R.edge A ∈ p.edges, A.val.trace

theorem walkTrace_cons (hwall : R.WallContact) (h : R.forest.Adj u v)
    (p : R.forest.Walk v w) (A : ↥R.internal) (ha : R.edge A = s(u,v)) :
    R.walkTrace (.cons h p) = A.val.trace ∪ R.walkTrace p := by
  ext x
  simp only [walkTrace,mem_iUnion,Walk.edges_cons,List.mem_cons,mem_union]
  constructor
  · rintro ⟨B,hB,hx⟩
    rcases hB with hB|hB
    · exact Or.inl ((R.edge_injective hwall (hB.trans ha.symm)) ▸ hx)
    · exact Or.inr ⟨B,hB,hx⟩
  · rintro (hx|⟨B,hB,hx⟩)
    · exact ⟨A,Or.inl ha,hx⟩
    · exact ⟨B,Or.inr hB,hx⟩

theorem walkTrace_subset (p : R.forest.Walk u v) : R.walkTrace p ⊆ R.G :=
  iUnion_subset fun A => iUnion_subset fun _ => R.trace_sub A

theorem walkTrace_inter (hwall : R.WallContact) (h : R.forest.Adj u v)
    (p : R.forest.Walk v w) (hp : (Walk.cons h p).IsPath)
    (A : ↥R.internal) (ha : R.edge A = s(u,v)) :
    A.val.trace ∩ R.walkTrace p ⊆ {R.pos v} := by
  rintro x ⟨hxA,hx⟩
  obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
  have hno := (Walk.cons_isPath_iff h p).mp hp
  have hn : A.val ≠ B.val := by
    intro he
    have h' := (congrArg R.edge (Subtype.ext he : A = B)).symm.trans ha
    exact hno.2 (Walk.mem_support_of_mem_edges hB (h'.symm ▸ Sym2.mem_mk_left _ _))
  have hxA' := hxA
  have hxB' := hxB
  rw [Arc.trace_eq] at hxA' hxB'
  have hA := hxA'.resolve_left (fun h => disjoint_left.mp
    (R.disjoint (R.subset A.property) (R.subset B.property) hn) h hxB)
  have hB' := hxB'.resolve_left (fun h => disjoint_left.mp
    (R.disjoint (R.subset B.property) (R.subset A.property) hn.symm) h hxA)
  have hx : ∃ z ∈ R.edge B, x = R.pos z := by
    rcases hB' with h'|h'
    · exact ⟨_,Sym2.mem_mk_left _ _,h'.trans (R.pos_first B).symm⟩
    · exact ⟨_,Sym2.mem_mk_right _ _,h'.trans (R.pos_last B).symm⟩
  obtain ⟨z,hz,hx⟩ := hx
  have hz' := Walk.mem_support_of_mem_edges hB hz
  have he : x = R.pos u ∨ x = R.pos v := by
    rw [edge,Sym2.eq_iff] at ha
    rcases hA with hA|hA <;> rcases ha with e|e
    · exact Or.inl (hA.trans ((R.pos_first A).symm.trans (congrArg R.pos e.1)))
    · exact Or.inr (hA.trans ((R.pos_first A).symm.trans (congrArg R.pos e.1)))
    · exact Or.inr (hA.trans ((R.pos_last A).symm.trans (congrArg R.pos e.2)))
    · exact Or.inl (hA.trans ((R.pos_last A).symm.trans (congrArg R.pos e.2)))
  refine he.resolve_left fun hxu => hno.2 ?_
  have e : z = u := R.support_injective hwall (.cons h p) hp (List.mem_cons_of_mem _ hz')
    ((Walk.cons h p).start_mem_support) (hx.symm.trans hxu)
  exact e ▸ hz'


theorem oriented_edge (A : ↥R.internal) (ha : R.edge A = s(u,v)) :
    ∃ P : Curve, P.start = R.pos u ∧ P.finish = R.pos v ∧
      P.trace = A.val.trace ∧ InjOn P.f (Icc 0 1) ∧
      P.length = armLength (R.arms A).y (R.arms A).x := by
  obtain ⟨P,h₀,h₁,htr,hi,hl⟩ := R.edge_path A
  rw [edge,Sym2.eq_iff] at ha
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨P,h₀,h₁,htr,hi,hl⟩
  · exact ⟨P.reverse,P.reverse_start.trans h₁,P.reverse_finish.trans h₀,
      P.reverse_trace.trans htr,P.reverse_simple hi,P.reverse_length.trans hl⟩

def walkLength (p : R.forest.Walk u v) : ℝ :=
  ∑ A : ↥R.internal, if R.edge A ∈ p.edges then armLength (R.arms A).y (R.arms A).x else 0

theorem walkLength_cons (hwall : R.WallContact) (h : R.forest.Adj u v)
    (p : R.forest.Walk v w) (hp : (Walk.cons h p).IsPath) (A : ↥R.internal)
    (ha : R.edge A = s(u,v)) :
    R.walkLength (.cons h p) = armLength (R.arms A).y (R.arms A).x + R.walkLength p := by
  let f := fun B : ↥R.internal => if B = A then armLength (R.arms A).y (R.arms A).x else 0
  have hf : (∑ B, f B) = armLength (R.arms A).y (R.arms A).x := by simp [f]
  rw [← hf,walkLength,walkLength,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  simp only [Walk.edges_cons,List.mem_cons]
  by_cases e : B = A
  · subst B
    have hn : R.edge A ∉ p.edges := fun h' =>
      ((Walk.cons_isPath_iff h p).mp hp).2
        (Walk.mem_support_of_mem_edges h' (ha.symm ▸ Sym2.mem_mk_left _ _))
    simp [f,ha,show s(u,v) ∉ p.edges from ha ▸ hn]
  · have hn : R.edge B ≠ s(u,v) := fun e' => e (R.edge_injective hwall (e'.trans ha.symm))
    simp [f,e,hn]

/-- A nontrivial simple path in the forest has a simple Lipschitz
parametrisation with precisely the desired trace and total length. -/
theorem walk_curve (hwall : R.WallContact) (p : R.forest.Walk u v)
    (hp : p.IsPath) (hne : u ≠ v) :
    ∃ P : Curve, P.start = R.pos u ∧ P.finish = R.pos v ∧
      P.trace = R.walkTrace p ∧ InjOn P.f (Icc 0 1) ∧ P.length = R.walkLength p := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u v w h p ih =>
    obtain ⟨A,ha⟩ := (R.forest_adj u v).mp h
    obtain ⟨P,h₀,h₁,ht,hi,hl⟩ := R.oriented_edge A ha
    have htr := R.walkTrace_cons hwall h p A ha
    have hlen := R.walkLength_cons hwall h p hp A ha
    by_cases he : v = w
    · subst w
      have hnil : p = .nil := by cases p <;> simp_all [Walk.isPath_iff_nil]
      have htr' : R.walkTrace p = ∅ := by simp [walkTrace,hnil]
      have hlen' : R.walkLength p = 0 := by simp [walkLength,hnil]
      exact ⟨P,h₀,h₁,by rw [htr,htr',union_empty,ht],hi,by rw [hlen,hlen',add_zero,hl]⟩
    obtain ⟨Q,h₂,h₃,hq,hq',hl'⟩ := ih hp.of_cons he
    have hjoin := h₁.trans h₂.symm
    refine ⟨P.glue Q hjoin,by rw [Curve.glue_start,h₀],by rw [Curve.glue_finish,h₃],?_,?_,?_⟩
    · rw [Curve.glue_trace,ht,hq,htr]
    · apply Curve.glue_simple hjoin hi hq'
      rw [ht,hq,h₁]
      exact R.walkTrace_inter hwall h p hp A ha
    · rw [Curve.glue_length,hl,hl',hlen]

end
end Ritangle2020.ReducedGraph
