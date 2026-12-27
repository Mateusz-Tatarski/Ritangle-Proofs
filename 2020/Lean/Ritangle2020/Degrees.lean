module

public import Ritangle2020.PlanarReduction

@[expose] public section

/-! Count wall incidences with multiplicity. Splitting one wall vertex
into a leaf for each incident edge gives one leaf per such incidence. -/
namespace Ritangle2020.ReducedGraph
open Set Excursions
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

def vertices := ⋃ A ∈ R.internal, A.ends

def degree (x : Plane) : ℕ := by
  classical
  exact ∑ A ∈ R.internal, if x ∈ A.ends then 1 else 0

theorem vertices_finite : R.vertices.Finite :=
  R.internal.finite_toSet.biUnion fun _ _ => (finite_singleton _).insert _

theorem incident_other {x : Plane} (hx : x ∈ interior (rectangle a))
    {A : Arc} (ha : A ∈ R.internal) (hxA : x ∈ A.ends) :
    ∃ B ∈ R.internal, B ≠ A ∧ x ∈ B.ends := by
  classical
  let H := ⋃ B ∈ (R.edges : Set Arc) \ {A}, B.trace
  have hH : IsClosed H := R.edges.finite_toSet.sdiff.isClosed_biUnion fun B _ => B.compact.isClosed
  have hAE := R.subset ha
  have hAt : A.trace ⊆ R.G :=
    R.cover.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A hAE
  have hcl : IsClosed (R.G \ A.core) := isOpen_compl_iff.mp
    (open_subarc R.edges.finite_toSet R.cover R.disjoint hAE le_rfl le_rfl A.lt)
  obtain ⟨hn,C,he,hAC,hCG⟩ := R.cycles A hAE
  have hj := A.return_path hAt hcl he hAC hCG
  have hcov : R.G \ A.core ⊆ H ∪ A.ends := by
    rintro y ⟨hy,hy'⟩
    obtain ⟨B,hB,hyB⟩ := mem_iUnion₂.mp (R.cover ▸ hy)
    by_cases e : B = A
    · subst B
      rw [A.trace_eq] at hyB
      exact Or.inr (hyB.resolve_left hy')
    exact Or.inl (mem_iUnion₂.mpr ⟨B,⟨hB,e⟩,hyB⟩)
  have hxH : x ∈ H := by
    by_contra h
    obtain ⟨y,hy,hxy,hj'⟩ : ∃ y ∈ A.ends, x ≠ y ∧ JoinedIn (R.G \ A.core) x y := by
      rcases hxA with rfl|rfl
      · exact ⟨_,Or.inr rfl,hn,hj⟩
      · exact ⟨_,Or.inl rfl,hn.symm,hj.symm⟩
    let K := H ∪ (A.ends \ {x})
    have hK : IsClosed K := hH.union (((finite_singleton _).insert _).sdiff.isClosed)
    have hU : R.G \ A.core ⊆ {x} ∪ K := by
      intro z hz
      by_cases e : z = x
      · exact Or.inl e
      exact Or.inr ((hcov hz).imp id (fun hz' => ⟨hz',e⟩))
    have hp := (isConnected_range hj'.somePath.continuous).isPreconnected
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hp _ _ isClosed_singleton hK
      ((range_subset_iff.mpr hj'.somePath_mem).trans hU)
      ⟨x,⟨0,hj'.somePath.source⟩,rfl⟩
      ⟨y,⟨1,hj'.somePath.target⟩,Or.inr ⟨hy,hxy.symm⟩⟩
    change z = x at hz
    subst z
    exact hz'.elim h (fun e => e.2 rfl)
  obtain ⟨B,⟨hb,hne⟩,hxB⟩ := mem_iUnion₂.mp hxH
  have hb' : B ∈ R.internal := by
    by_contra h
    exact (B.trace_on_wall (R.wallEdges B hb h) hxB).2 hx
  rw [B.trace_eq] at hxB
  refine ⟨B,hb',hne,hxB.resolve_left fun h => ?_⟩
  exact disjoint_left.mp (R.disjoint hb hAE hne) h (A.trace_eq.symm ▸ Or.inr hxA)

theorem degree_lower {x : Plane} (hx : x ∈ R.vertices ∩ interior (rectangle a)) :
    2 ≤ R.degree x := by
  classical
  obtain ⟨A,ha,hxA⟩ := mem_iUnion₂.mp hx.1
  obtain ⟨B,hb,hn,hxB⟩ := R.incident_other hx.2 ha hxA
  have hsub : {A,B} ⊆ R.internal := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => if x ∈ C.ends then 1 else 0)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hn.symm,ite_eq_left hxA,ite_eq_left hxB] at h
  exact h

theorem degree_sum :
    ∑ x ∈ R.vertices_finite.toFinset, R.degree x = 2 * R.internal.card := by
  classical
  let V := R.vertices_finite.toFinset
  have he (A : Arc) (ha : A ∈ R.internal) : ∑ x ∈ V, (if x ∈ A.ends then 1 else 0) = 2 := by
    let S := ({A.γ A.l,A.γ A.r} : Finset Plane)
    have hs : S ⊆ V := by
      intro x hx
      apply R.vertices_finite.mem_toFinset.mpr
      exact mem_iUnion₂.mpr ⟨A,ha,by simpa [S,Arc.ends] using hx⟩
    rw [← Finset.sum_subset hs]
    · rw [Finset.sum_pair (R.cycles A (R.subset ha)).1]
      simp [Arc.ends]
    · intro x _ hn
      exact ite_eq_right (by simpa [S,Arc.ends] using hn)
  unfold degree
  rw [Finset.sum_comm]
  calc
    _ = ∑ A ∈ R.internal, (2:ℕ) := Finset.sum_congr rfl he
    _ = _ := by simp [mul_comm]

/-- The sum counts each endpoint separately, including coincident wall
contacts of different internal edges. -/
theorem wall_leaf_bound :
    ∑ x ∈ (R.vertices_finite.inter_of_left (frontier (rectangle a))).toFinset,
      R.degree x ≤ 6 := by
  classical
  let V := R.vertices_finite.toFinset
  let W := (R.vertices_finite.inter_of_left (frontier (rectangle a))).toFinset
  let U := (R.vertices_finite.inter_of_left (interior (rectangle a))).toFinset
  have hV : V = U ∪ W := by
    ext x
    simp only [V,U,W,Finset.mem_union,Finite.mem_toFinset,mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨A,ha,hxA⟩ := mem_iUnion₂.mp hx
      have hxG : x ∈ R.G := R.cover.symm ▸
        (mem_iUnion₂.mpr ⟨A,R.subset ha,A.trace_eq.symm ▸ Or.inr hxA⟩)
      have hxR := R.asDissection.contained hxG
      by_cases hi : x ∈ interior (rectangle a)
      · exact Or.inl ⟨hx,hi⟩
      exact Or.inr ⟨hx,subset_closure hxR,hi⟩
    · exact fun h => h.elim And.left And.left
  have hd : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ((R.vertices_finite.inter_of_left _).mem_toFinset.mp hy).2.2
      ((R.vertices_finite.inter_of_left _).mem_toFinset.mp hx).2
  have h₁ : 2 * U.card ≤ ∑ x ∈ U, R.degree x := by
    rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hx => R.degree_lower ((R.vertices_finite.inter_of_left _).mem_toFinset.mp hx)
  have h₂ : R.internal.card ≤ U.card + 3 := by
    have h := D.edge_count_upper R.support R.internal
      (fun A ha => R.cover.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A (R.subset ha))
      (fun A ha => (R.paths ⟨A,ha⟩).1 ▸ (R.arms ⟨A,ha⟩).core_sub.trans inter_subset_right)
      (R.disjoint.mono R.subset)
    change R.internal.card ≤ (R.vertices ∩ interior (rectangle a)).ncard + 3 at h
    rw [ncard_eq_toFinset_card _ (R.vertices_finite.inter_of_left _)] at h
    exact h
  have he : ∑ x ∈ U, R.degree x + ∑ x ∈ W, R.degree x = 2 * R.internal.card := by
    rw [← Finset.sum_union hd,← hV]
    exact R.degree_sum
  change ∑ x ∈ W, R.degree x ≤ 6
  omega

end
end Ritangle2020.ReducedGraph
