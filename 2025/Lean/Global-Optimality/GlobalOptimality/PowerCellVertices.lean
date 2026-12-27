module

public import GlobalOptimality.FinitePowerCells

@[expose] public section

open Set Filter
open scoped Topology

namespace GlobalOptimality

/-- Same-centre power comparisons are constant. Otherwise a nonzero
perpendicular direction preserves their affine difference. -/
private theorem powerLinear_perpendicular (c d : ℂ) (h : c ≠ d) :
    ∃ v : ℂ, v ≠ 0 ∧ powerLinear c d v = 0 := by
  let v := point (-(d.im-c.im)) (d.re-c.re)
  refine ⟨v,?_,?_⟩
  · intro hv
    apply h
    have hr := congrArg Complex.im hv
    have hi := congrArg Complex.re hv
    change d.re-c.re=0 at hr
    change -(d.im-c.im)=0 at hi
    exact Complex.ext (by linarith) (by linarith)
  · rw [powerLinear_apply]
    change (d.re-c.re)*(-(d.im-c.im)) + (d.im-c.im)*(d.re-c.re)=0
    ring

/-- A vertex, characterized by having no nontrivial midpoint
representation in its cell, has two distinct active neighbouring
addresses. The proof uses a small displacement along a direction
preserving all active comparisons. -/
theorem Arrangement.vertex_has_active_triple (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d : DiscAddress A} (hd : d.index ∈ I) {x : ℂ} (hx : x ∈ A.powerCell I ρ d)
    (vertex : ∀ y z : ℂ, y ∈ A.powerCell I ρ d → z ∈ A.powerCell I ρ d →
      y+z=x+x → y=z) :
    ∃ e f : DiscAddress A, e.index ∈ I ∧ f.index ∈ I ∧
      d ≠ e ∧ e ≠ f ∧ f ≠ d ∧
      discPower d.position (ρ d.index) x = discPower e.position (ρ e.index) x ∧
      discPower d.position (ρ d.index) x = discPower f.position (ρ f.index) x := by
  classical
  by_contra hn
  obtain ⟨F,hF,heq⟩ := A.powerCell_finite_comparisons I ρ d hd
  let active := fun e : DiscAddress A =>
    discPower d.position (ρ d.index) x = discPower e.position (ρ e.index) x
  have hd0 (v : ℂ) : powerLinear d.position d.position v = 0 := by
    rw [powerLinear_apply]
    ring
  have hv : ∃ v : ℂ, v ≠ 0 ∧ ∀ e ∈ F, active e → powerLinear d.position e.position v = 0 := by
    by_cases hne : ∃ e ∈ F, d ≠ e ∧ active e
    · obtain ⟨e,hem,hde,hea⟩ := hne
      obtain ⟨v,hv,hve⟩ := powerLinear_perpendicular _ _ (DiscAddress.position_ne hde)
      refine ⟨v,hv,?_⟩
      intro f hfm hfa
      by_cases hdf : d=f
      · subst f
        exact hd0 v
      · by_cases hef : e=f
        · subst f
          exact hve
        · exact (hn ⟨e,f,hF e hem,hF f hfm,hde,hef,Ne.symm hdf,hea,hfa⟩).elim
    · refine ⟨1,one_ne_zero,?_⟩
      intro e hem hea
      have hde : d=e := by by_contra h; exact hne ⟨e,hem,h,hea⟩
      subst e
      exact hd0 1
  obtain ⟨v,hv,hactive⟩ := hv
  let path := fun t : ℝ => x+(t:ℂ)*v
  have hcont : Continuous path := by unfold path; fun_prop
  have hall : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e ∈ F,
      discPower d.position (ρ d.index) (path t) ≤ discPower e.position (ρ e.index) (path t) := by
    apply (eventually_all_finset F).2
    intro e hem
    by_cases h : active e
    · exact Eventually.of_forall fun t => by
        apply sub_nonpos.mp
        rw [discPower_sub]
        have he : powerLinear d.position e.position (path t) =
            powerLinear d.position e.position x := by
          change powerLinear d.position e.position (x+t • v)=_
          rw [map_add,map_smul,hactive e hem h,smul_zero,add_zero]
        rw [he,← discPower_sub]
        exact sub_nonpos.mpr h.le
    · have hs := lt_of_le_of_ne (hx e (hF e hem)) h
      have hm : {t : ℝ | discPower d.position (ρ d.index) (path t) <
          discPower e.position (ρ e.index) (path t)} ∈ 𝓝 (0:ℝ) :=
        (isOpen_lt ((discPower_continuous _ _).comp hcont)
          ((discPower_continuous _ _).comp hcont)).mem_nhds (by simpa [path] using hs)
      apply Filter.mem_of_superset hm
      intro t ht
      change discPower d.position (ρ d.index) (path t) <
        discPower e.position (ρ e.index) (path t) at ht
      change discPower d.position (ρ d.index) (path t) ≤
        discPower e.position (ρ e.index) (path t)
      exact ht.le
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hall
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htpos : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.le]
    dsimp [t]
    linarith
  have htneg : -t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg ht.le]
    dsimp [t]
    linarith
  have hy : path t ∈ A.powerCell I ρ d := by rw [heq]; exact hball htpos
  have hz : path (-t) ∈ A.powerCell I ρ d := by rw [heq]; exact hball htneg
  have hmid : path t+path (-t)=x+x := by dsimp [path]; push_cast; ring
  have he := vertex _ _ hy hz hmid
  have hzero : ((2*t:ℝ):ℂ)*v=0 := by
    have hh : path t-path (-t)=0 := sub_eq_zero.mpr he
    convert hh using 1
    dsimp [path]
    push_cast
    ring
  exact (mul_ne_zero (by exact_mod_cast (show (2:ℝ)*t ≠ 0 by positivity)) hv) hzero

/-- Clearance at every power-cell vertex of a separated subpacking.
The radii can be the original ones or a certified set of replacements. -/
theorem Arrangement.powerCell_vertex_clearance (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ) {s : ℝ} (hs : 0 < s)
    (hr : ∀ i ∈ I, s ≤ ρ i)
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      ρ d.index+ρ e.index ≤ dist d.position e.position)
    {d : DiscAddress A} (hd : d.index ∈ I) {x : ℂ} (hx : x ∈ A.powerCell I ρ d)
    (vertex : ∀ y z : ℂ, y ∈ A.powerCell I ρ d → z ∈ A.powerCell I ρ d →
      y+z=x+x → y=z) :
    (ρ d.index)*s^2/((ρ d.index)+2*s) ≤ discPower d.position (ρ d.index) x := by
  obtain ⟨e,f,he,hf,hde,hef,hfd,hx₁,hx₂⟩ := A.vertex_has_active_triple I ρ hd hx vertex
  have h₁ := hs.trans_le (hr d.index hd)
  have h₂ := hs.trans_le (hr e.index he)
  have h₃ := hs.trans_le (hr f.index hf)
  exact triple_power_uniform_lower h₁ hs (hr e.index he) (hr f.index hf)
    (power_active_triple_clearance ρ h₁ h₂ h₃ (hsep d e hd he hde)
      (hsep e f he hf hef) (hsep f d hf hd hfd) hx₁ hx₂)

end GlobalOptimality

end
