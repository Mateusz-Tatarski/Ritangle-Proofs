module

public import Ritangle2020.Phase

@[expose] public section

/-! A real lift of a product of powers of planar phases forces the total
exponent of the marks in each bounded complementary component to vanish.
Here the component contains only the first of the three marks. -/
namespace Ritangle2020
open Set Metric
open scoped Topology unitInterval
noncomputable section

/-- A nonzero power of the identity on the circle has no continuous real lift. -/
theorem no_circle_lift_zpow (n : ℤ) (hn : n ≠ 0) (f : Circle → ℝ)
    (hf : Continuous f) (h : ∀ z, Circle.exp (f z) = z ^ n) : False := by
  let γ := fun t : unitInterval => Circle.exp (2*Real.pi*t)
  have hγ : Continuous γ := Circle.exp.continuous.comp (by fun_prop)
  let d := fun t : unitInterval => f (γ t) - n • (2*Real.pi*(t:ℝ))
  have hd : Continuous d := (hf.comp hγ).sub (by fun_prop)
  have hzero (t : unitInterval) : Circle.exp (d t) = 1 := by
    simp [d,Circle.exp_sub,h,γ]
  have he := Circle.isCoveringMap_exp.const_of_comp hd
    (fun t u => (hzero t).trans (hzero u).symm) 1 0
  have hmul : (n:ℝ) * (2*Real.pi) = 0 := by
    simpa [d,γ,zsmul_eq_mul] using he
  exact (mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)) hmul

/-- If a bounded complementary component contains just the first mark,
a nonzero exponent on that mark obstructs a real lift of the product. -/
theorem no_phase_product_lift {S : Set Plane} (hs : IsClosed S) {p q r : Plane}
    (hp : p ∉ S) (hq : q ∉ S) (hr : r ∉ S)
    (hsepq : q ∉ connectedComponentIn Sᶜ p) (hsepr : r ∉ connectedComponentIn Sᶜ p)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ p))
    (n m : ℤ) (hn : n ≠ 0) (f : Plane → ℝ) (hf : ContinuousOn f S)
    (h : ∀ x ∈ S, Circle.exp (f x) = phase p r x ^ n * phase q r x ^ m) : False := by
  classical
  let U := connectedComponentIn Sᶜ p
  have hu : IsOpen U := hs.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have hcl : closure U ⊆ U ∪ S := closure_component_subset_union hs p
  have hdir (y : Plane) (hy : y ∉ S) (hy' : y ∉ U) : ContinuousOn (direction y) (closure U) :=
    (direction_continuous y).mono fun x hx he =>
      ((hcl ((show x = y from he) ▸ hx)).elim hy' hy)
  obtain ⟨g, hg⟩ := (ContinuousMap.mk (S.domRestrict f) hf.domRestrict).exists_extension'
    hs.isClosedEmbedding_subtypeVal
  let inside := fun x : Plane => direction q x ^ m * direction r x ^ (-n-m) * (Circle.exp (g x))⁻¹
  let outside := fun x : Plane => direction p x ^ (-n)
  have hagree (x : Plane) (hx : x ∈ S) : outside x = inside x := by
    have hg' : Circle.exp (g x) = phase p r x ^ n * phase q r x ^ m :=
      (congrArg Circle.exp (congrFun hg ⟨x,hx⟩)).trans (h x hx)
    dsimp [inside,outside]
    rw [hg',phase,phase,div_zpow,div_zpow,zpow_sub,zpow_neg,zpow_neg]
    simp [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]
  let F := fun x => if x ∈ U then inside x else outside x
  have hc₁ : ContinuousOn F (closure U) := by
    have hi : ContinuousOn inside (closure U) :=
      (((hdir q hq hsepq).zpow m).mul ((hdir r hr hsepr).zpow (-n-m))).mul
        (Circle.exp.continuous.comp g.continuous).continuousOn.inv
    refine hi.congr fun x hx => ?_
    unfold F
    split
    · rfl
    · next hxu => exact hagree x ((hcl hx).resolve_left hxu)
  have hc₂ : ContinuousOn F Uᶜ := by
    have hd : ContinuousOn (direction p) Uᶜ :=
      (direction_continuous p).mono fun x hx he => hx ((show x = p from he).symm ▸ hpU)
    exact (hd.zpow (-n)).congr (fun x hx => ite_eq_right hx)
  have hc : Continuous F := by
    rw [← continuousOn_univ, ← show closure U ∪ Uᶜ = univ from
      eq_univ_of_forall (fun x => by by_cases hx : x ∈ U; exact Or.inl (subset_closure hx); exact Or.inr hx)]
    exact hc₁.union_of_isClosed hc₂ isClosed_closure hu.isClosed_compl
  obtain ⟨G, hG, hF⟩ := plane_lift F hc
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp hb
  let d := |R| + 1
  have hd : 0 < d := by unfold d; positivity
  apply no_circle_lift_zpow (-n) (neg_ne_zero.mpr hn)
    (fun z => G (around p d z)) (hG.comp (around_continuous p d))
  intro z
  have hz : around p d z ∉ U := by
    intro he
    have hh := mem_closedBall.mp (hR he)
    rw [around_dist,abs_of_pos hd] at hh
    unfold d at hh
    linarith [le_abs_self R]
  rw [hF,show F (around p d z) = outside (around p d z) from ite_eq_right hz]
  simp only [outside,around_direction p hd]

end
end Ritangle2020
