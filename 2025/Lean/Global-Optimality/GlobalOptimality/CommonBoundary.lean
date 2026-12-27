module

public import GlobalOptimality.LocalFiniteness
public import GlobalOptimality.ClearanceAlgebra

@[expose] public section

open Set

namespace GlobalOptimality

private theorem outward_of_dot {p c v : ℂ} {k : ℝ} (hk : 0 < k)
    (hv : v ≠ 0) (hd : 0 ≤ planeDot (p-c) v) :
    dist p c < dist (p+(k:ℂ)*v) c := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvs : v.re^2+v.im^2 = ‖v‖^2 := by
    rw [← planeDot_norm_sq,planeDot]
    ring
  have hdiff : dist (p+(k:ℂ)*v) c ^ 2 - dist p c ^ 2 =
      2*k*planeDot (p-c) v+k^2*(v.re^2+v.im^2) := by
    rw [dist_sq_coordinates,dist_sq_coordinates,planeDot]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [hvs] at hdiff
  have hpos : 0 < dist (p+(k:ℂ)*v) c ^ 2 - dist p c ^ 2 := by
    rw [hdiff]
    positivity
  by_contra! hbad
  have h := pow_le_pow_left₀ dist_nonneg hbad 2
  linarith

/-- Every common boundary point of two positive-radius balls is approached
by points outside both balls, including exterior tangency. -/
theorem common_boundary_in_closure_exterior {p c d : ℂ} {r t : ℝ}
    (hr : 0 < r) (hc : dist p c = r) (hd : dist p d = t) :
    p ∈ closure {q : ℂ | r < dist q c ∧ t < dist q d} := by
  let u := p-c
  let w := point (-u.im) u.re
  have hu : u ≠ 0 := by
    intro h
    have hh : dist p c = 0 := by rw [dist_eq_norm]; change ‖u‖=0; simp [h]
    linarith
  have hw : w ≠ 0 := by
    intro h
    apply hu
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    change -u.im = 0 at h₁
    change u.re = 0 at h₂
    apply Complex.ext <;> simp [h₂,neg_eq_zero.mp h₁]
  have hw₀ : planeDot u w = 0 := by
    unfold planeDot
    change u.re*(-u.im)+u.im*u.re=0
    ring
  let v := if 0 ≤ planeDot (p-d) w then w else -w
  have hv : v ≠ 0 := by
    unfold v
    split <;> simpa using hw
  have hv₁ : 0 ≤ planeDot (p-c) v := by
    change 0 ≤ planeDot u v
    unfold v
    split
    · rw [hw₀]
    · have h : planeDot u (-w) = -planeDot u w := by simp [planeDot]; ring
      rw [h,hw₀,neg_zero]
  have hv₂ : 0 ≤ planeDot (p-d) v := by
    unfold v
    split
    · assumption
    · rename_i hn
      have h : planeDot (p-d) (-w) = -planeDot (p-d) w := by simp [planeDot]; ring
      rw [h]
      linarith
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hn := norm_pos_iff.mpr hv
  let k := ε/(2*‖v‖)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨p+(k:ℂ)*v,⟨hc ▸ outward_of_dot hk hv hv₁,hd ▸ outward_of_dot hk hv hv₂⟩,?_⟩
  rw [dist_comm,dist_eq_norm,show p+(k:ℂ)*v-p=(k:ℂ)*v by abel,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk.le]
  have he : k*‖v‖ = ε/2 := by dsimp [k]; field_simp
  rw [he]
  linarith

/-- A common boundary point of two enlarged discs forces a third enlarged
disc through that point. Closedness of the remaining union handles
tangencies and avoids a generic-position assumption. -/
theorem Arrangement.third_at_common_boundary (A : Arrangement) {d e : DiscAddress A}
    {p : ℂ} (hd : dist p d.position = d.size+(707107:ℝ)/1000000)
    (he : dist p e.position = e.size+(707107:ℝ)/1000000) :
    ∃ f : DiscAddress A, f ≠ d ∧ f ≠ e ∧
      dist p f.position ≤ f.size+(707107:ℝ)/1000000 := by
  let h := (707107:ℝ)/1000000
  let U := ⋃ f ∈ {f : DiscAddress A | f ≠ d ∧ f ≠ e},
    Metric.closedBall f.position (f.size+h)
  have hU : IsClosed U := A.closed_enlarged_union h _
  have hp := common_boundary_in_closure_exterior (by
    have hr := A.radius_pos d.index
    change 0 < d.size at hr
    positivity) hd he
  have hsub : {q : ℂ | d.size+h < dist q d.position ∧ e.size+h < dist q e.position} ⊆ U := by
    intro q hq
    obtain ⟨i,a,b,hq'⟩ := A.rational_enlarged_cover q
    let f : DiscAddress A := ⟨i,a,b⟩
    change dist q f.position ≤ f.size+h at hq'
    have hfd : f ≠ d := by
      intro hh
      rw [hh] at hq'
      exact (not_le_of_gt hq.1) hq'
    have hfe : f ≠ e := by
      intro hh
      rw [hh] at hq'
      exact (not_le_of_gt hq.2) hq'
    change q ∈ ⋃ f ∈ {f : DiscAddress A | f ≠ d ∧ f ≠ e},
      Metric.closedBall f.position (f.size+h)
    simp only [mem_iUnion]
    exact ⟨f,⟨hfd,hfe⟩,hq'⟩
  have hp' := closure_mono hsub hp
  rw [hU.closure_eq] at hp'
  change p ∈ ⋃ f ∈ {f : DiscAddress A | f ≠ d ∧ f ≠ e},
    Metric.closedBall f.position (f.size+h) at hp'
  simp only [mem_iUnion] at hp'
  obtain ⟨f,hf,hfp⟩ := hp'
  exact ⟨f,hf.1,hf.2,hfp⟩

end GlobalOptimality

end
