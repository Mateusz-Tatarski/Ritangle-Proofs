module

public import GlobalOptimality.OwnerCap

@[expose] public section

open Set

namespace GlobalOptimality

/-- Every disc participates in a triple intersection after the common
enlargement. The other two addresses are distinct even at tangency. -/
theorem Arrangement.enlarged_triple_at_disc (A : Arrangement) (d : DiscAddress A) :
    ∃ e f : DiscAddress A, d ≠ e ∧ e ≠ f ∧ f ≠ d ∧
      ∃ z : ℂ, dist d.position z ≤ d.size+(707107:ℝ)/1000000 ∧
        dist e.position z ≤ e.size+(707107:ℝ)/1000000 ∧
        dist f.position z ≤ f.size+(707107:ℝ)/1000000 := by
  let h := (707107:ℝ)/1000000
  have hh : 0 < h := by norm_num [h]
  have hd : 0 < d.size := A.radius_pos d.index
  let p := d.position+((d.size+h:ℝ):ℂ)
  have hp : dist p d.position = d.size+h := by
    rw [dist_eq_norm,show p-d.position = ((d.size+h:ℝ):ℂ) by dsimp [p]; abel,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos hd hh)]
  let U := ⋃ e ∈ {e : DiscAddress A | e ≠ d}, Metric.closedBall e.position (e.size+h)
  have hU : IsClosed U := A.closed_enlarged_union h _
  have hsub : {q : ℂ | d.size+h < dist q d.position ∧ d.size+h < dist q d.position} ⊆ U := by
    intro q hq
    obtain ⟨i,a,b,hcover⟩ := A.rational_enlarged_cover q
    let e : DiscAddress A := ⟨i,a,b⟩
    change dist q e.position ≤ e.size+h at hcover
    have hne : e ≠ d := by
      intro he
      rw [he] at hcover
      exact (not_le_of_gt hq.1) hcover
    change q ∈ ⋃ e ∈ {e : DiscAddress A | e ≠ d}, Metric.closedBall e.position (e.size+h)
    simp only [mem_iUnion]
    exact ⟨e,hne,hcover⟩
  have hpU := closure_mono hsub (common_boundary_in_closure_exterior (add_pos hd hh) hp hp)
  rw [hU.closure_eq] at hpU
  change p ∈ ⋃ e ∈ {e : DiscAddress A | e ≠ d}, Metric.closedBall e.position (e.size+h) at hpU
  simp only [mem_iUnion] at hpU
  obtain ⟨e,hed,hpe⟩ := hpU
  have he : 0 < e.size := A.radius_pos e.index
  have hsep := DiscAddress.separation (Ne.symm hed)
  have hle : dist d.position e.position ≤ d.size+h+(e.size+h) := by
    have hpe' := Metric.mem_closedBall.mp hpe
    linarith [dist_triangle d.position p e.position,dist_comm d.position p]
  obtain ⟨q,hqd,hqe⟩ := circles_common_boundary (c := d.position) (d := e.position)
    (R := d.size+h) (S := e.size+h) (by positivity) (by positivity)
    (by linarith) hle (by linarith) (by linarith)
  obtain ⟨f,hfd,hfe,hfq⟩ := A.third_at_common_boundary hqd hqe
  exact ⟨e,f,Ne.symm hed,Ne.symm hfe,hfd,q,
    by simpa only [dist_comm,h] using hqd.le,
    by simpa only [dist_comm,h] using hqe.le,
    by simpa only [dist_comm] using hfq⟩

/-- The forbidden-triple test can also cap the radius of every disc
without the row argument, when the same lower bound applies to both
other members of the forced triple. -/
theorem Arrangement.radius_lt_of_forbidden_pair (A : Arrangement) (d : DiscAddress A)
    {R b : ℚ} (htest : forbiddenTriple (707107/1000000) R b b = true)
    (hsmall : ∀ f : DiscAddress A, (b:ℝ) ≤ f.size) : d.size < (R:ℝ) := by
  by_contra! hlarge
  obtain ⟨e,f,hde,hef,hfd,hz⟩ := A.enlarged_triple_at_disc d
  have hne := A.no_triple_of_forbidden hde hef hfd htest hlarge (hsmall e) (hsmall f)
  exact hne (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hz)

end GlobalOptimality

end
