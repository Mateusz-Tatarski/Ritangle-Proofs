module

public import GlobalOptimality.PowerFace

@[expose] public section

open Set

namespace GlobalOptimality

/-- A non-interior point of the cell belongs to an active comparison
with a distinct address. The finite comparison theorem is essential here. -/
theorem Arrangement.power_boundary_has_face (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d : DiscAddress A} (hd : d.index ∈ I) {x : ℂ}
    (hx : x ∈ A.powerCell I ρ d) (hxi : x ∉ interior (A.powerCell I ρ d)) :
    ∃ e : DiscAddress A, e.index ∈ I ∧ d ≠ e ∧
      discPower d.position (ρ d.index) x = discPower e.position (ρ e.index) x := by
  classical
  by_contra hn
  obtain ⟨F,hF,hC⟩ := A.powerCell_finite_comparisons I ρ d hd
  let V := ⋂ e ∈ F.erase d, {y | discPower d.position (ρ d.index) y <
    discPower e.position (ρ e.index) y}
  have hV : IsOpen V := isOpen_biInter_finset fun e _ =>
    isOpen_lt (discPower_continuous _ _) (discPower_continuous _ _)
  have hxV : x ∈ V := by
    simp only [V,mem_iInter,mem_setOf_eq]
    intro e he
    obtain ⟨hed,heF⟩ := Finset.mem_erase.mp he
    exact lt_of_le_of_ne (hx e (hF e heF)) (fun heq => hn ⟨e,hF e heF,hed.symm,heq⟩)
  have hsub : V ⊆ A.powerCell I ρ d := by
    intro y hy
    rw [hC]
    intro e he
    by_cases hed : e=d
    · subst e
      exact le_rfl
    · simp only [V,mem_iInter,mem_setOf_eq] at hy
      exact (hy e (Finset.mem_erase.mpr ⟨hed,he⟩)).le
  exact hxi ((interior_maximal hsub hV) hxV)

/-- A ray through a point in the cell meets the boundary on or beyond
that point. This uses boundedness of the same-orbit power cell. -/
theorem Arrangement.power_ray_boundary (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d : DiscAddress A} (hd : d.index ∈ I) {x : ℂ}
    (hx : x ∈ A.powerCell I ρ d) (hxc : x ≠ d.position) :
    ∃ t : ℝ, 1 ≤ t ∧
      d.position+(t:ℂ)*(x-d.position) ∈ A.powerCell I ρ d ∧
      d.position+(t:ℂ)*(x-d.position) ∉ interior (A.powerCell I ρ d) := by
  let C := A.powerCell I ρ d
  let f := fun t : ℝ => d.position+(t:ℂ)*(x-d.position)
  let D := ‖A.u‖+‖A.v‖
  let L := D/dist x d.position+2
  have hdist : 0 < dist x d.position := dist_pos.mpr hxc
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 1 ≤ L := by dsimp [L]; linarith [div_nonneg hD hdist.le]
  have hcont : Continuous f := by unfold f; fun_prop
  let T := Icc 1 L ∩ f ⁻¹' C
  have hT : IsCompact T := isCompact_Icc.inter_right ((A.powerCell_closed I ρ d).preimage hcont)
  have h1 : 1 ∈ T := by
    refine ⟨⟨le_rfl,hL⟩,?_⟩
    change f 1 ∈ C
    have he : f 1=x := by simp [f]
    rwa [he]
  obtain ⟨t,ht,htop⟩ := hT.exists_isMaxOn ⟨1,h1⟩ continuous_id.continuousOn
  have ht₀ : 1 ≤ t := ht.1.1
  have htC : f t ∈ C := ht.2
  refine ⟨t,ht₀,htC,?_⟩
  intro hint
  have hnorm : dist (f t) d.position=t*dist x d.position := by
    unfold f
    rw [dist_eq_norm,show d.position+(t:ℂ)*(x-d.position)-d.position=(t:ℂ)*(x-d.position) by abel,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),← dist_eq_norm]
  have hb := A.powerCell_subset_ball I ρ d hd htC
  change dist (f t) d.position ≤ D at hb
  rw [hnorm] at hb
  have htL : t < L := by
    have h := (le_div_iff₀ hdist).2 hb
    dsimp [L]
    linarith
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hcont) t hint
  let a := t+min ε (L-t)/2
  have ha : t < a := by dsimp [a]; linarith [lt_min hε (sub_pos.mpr htL)]
  have haL : a ≤ L := by dsimp [a]; linarith [min_le_right ε (L-t)]
  have hab : a ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ha.le)]
    dsimp [a]
    linarith [min_le_left ε (L-t)]
  have haI : f a ∈ interior C := hball hab
  have haC : f a ∈ C := interior_subset haI
  have haT : a ∈ T := ⟨⟨ht₀.trans ha.le,haL⟩,haC⟩
  exact (not_le_of_gt ha) (htop haT)

end GlobalOptimality

end
