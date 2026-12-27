module

public import GlobalOptimality.ForbiddenTriple

@[expose] public section

open Set

namespace GlobalOptimality

theorem Arrangement.exists_size_bounds (A : Arrangement) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ d : DiscAddress A, lo ≤ d.size ∧ d.size ≤ hi := by
  have hne : (Finset.univ : Finset (Fin A.orbitCount)).Nonempty :=
    ⟨⟨0,A.orbitCount_pos⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ A.radius hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ A.radius hne
  exact ⟨A.radius i,A.radius j,A.radius_pos i,
    fun d => ⟨hi d.index (Finset.mem_univ _),hj d.index (Finset.mem_univ _)⟩⟩

/-- In a bounded region there are only finitely many disc addresses.
Finite radius classes give a uniform positive centre separation. -/
theorem Arrangement.finite_positions_in_closedBall (A : Arrangement) (p : ℂ) (R : ℝ) :
    {d : DiscAddress A | d.position ∈ Metric.closedBall p R}.Finite := by
  classical
  obtain ⟨lo,hi,hlo,hb⟩ := A.exists_size_bounds
  have hcompact : IsCompact (Metric.closedBall p R) := isCompact_closedBall _ _
  obtain ⟨s,hs,hcover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded lo hlo
  let t := {d : DiscAddress A | d.position ∈ Metric.closedBall p R}
  have hex (d : t) : ∃ q, q ∈ s ∧ d.val.position ∈ Metric.ball q lo := by
    simpa only [mem_iUnion, exists_prop] using hcover d.property
  let f (d : t) := (hex d).choose
  have hf : ∀ d : t, f d ∈ s ∧ d.val.position ∈ Metric.ball (f d) lo :=
    fun d => (hex d).choose_spec
  have hinj : Function.Injective f := by
    intro d e he
    apply Subtype.ext
    by_contra hne
    have hd := Metric.mem_ball.mp (hf d).2
    have he' := Metric.mem_ball.mp (hf e).2
    rw [← he] at he'
    have hsep := DiscAddress.separation hne
    linarith [(hb d.val).1,(hb e.val).1,dist_triangle d.val.position (f d) e.val.position,
      dist_comm (f d) e.val.position]
  have hfinite : (univ : Set t).Finite :=
    Set.Finite.of_injOn (fun d _ => (hf d).1) hinj.injOn hs
  have himage := hfinite.image (fun d : t => d.val)
  have hset : (fun d : t => d.val) '' (univ : Set t) = t := by
    ext d
    constructor
    · rintro ⟨e,_,rfl⟩
      exact e.property
    · intro hd
      exact ⟨⟨d,hd⟩,mem_univ _,rfl⟩
  rw [hset] at himage
  exact himage

/-- If every neighbourhood of p contains points covered by allowed
enlarged discs, then p is covered by an allowed disc. Only finitely many
addresses can contribute within distance one of p. -/
theorem Arrangement.closed_enlarged_union (A : Arrangement) (h : ℝ)
    (s : Set (DiscAddress A)) :
    IsClosed (⋃ d ∈ s, Metric.closedBall d.position (d.size+h)) := by
  classical
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨lo,hi,hlo,hbounds⟩ := A.exists_size_bounds
  let t := {d : DiscAddress A | d.position ∈ Metric.closedBall p (hi+h+1)} ∩ s
  have ht : t.Finite := (A.finite_positions_in_closedBall _ _).subset inter_subset_left
  let U := ⋃ d ∈ t, Metric.closedBall d.position (d.size+h)
  have hU : IsClosed U := ht.isClosed_biUnion (fun _ _ => Metric.isClosed_closedBall)
  have hpU : p ∈ closure U := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q,hq,hpq⟩ := Metric.mem_closure_iff.mp hp (min ε 1)
      (lt_min hε zero_lt_one)
    simp only [mem_iUnion] at hq
    obtain ⟨d,hds,hdq⟩ := hq
    have hdq' := Metric.mem_closedBall.mp hdq
    have hpq' := hpq.trans_le (min_le_right ε 1)
    have hdp : dist d.position p ≤ hi+h+1 := by
      linarith [(hbounds d).2,dist_triangle d.position q p, dist_comm d.position q,dist_comm q p]
    refine ⟨q,?_,hpq.trans_le (min_le_left ε 1)⟩
    change q ∈ ⋃ d ∈ t, Metric.closedBall d.position (d.size+h)
    simp only [mem_iUnion]
    exact ⟨d,⟨hdp,hds⟩,hdq⟩
  rw [hU.closure_eq] at hpU
  change p ∈ ⋃ d ∈ t, Metric.closedBall d.position (d.size+h) at hpU
  simp only [mem_iUnion] at hpU ⊢
  obtain ⟨d,hd,hpd⟩ := hpU
  exact ⟨d,hd.2,hpd⟩

end GlobalOptimality

end
