module

public import GlobalOptimality.Basic

@[expose] public section

namespace GlobalOptimality

/-- Shrink a disc toward a prescribed point. The new centre moves by at
most the radius removed, and its distance to the point decreases by that
amount unless it reaches the point. -/
theorem shrink_toward (c x : ℂ) {t a h : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hh : 0 ≤ h) (hx : dist x c ≤ t+h) :
    ∃ c' : ℂ, dist c' c ≤ t-a ∧ dist x c' ≤ a+h := by
  by_cases hd : dist x c ≤ t-a
  · exact ⟨x,hd,by simp; linarith⟩
  · have hd' : 0 < dist x c := lt_of_le_of_lt (sub_nonneg.mpr hat) (lt_of_not_ge hd)
    let k := (t-a)/dist x c
    have hk₀ : 0 ≤ k := div_nonneg (sub_nonneg.mpr hat) hd'.le
    have hk₁ : k ≤ 1 := (div_le_iff₀ hd').2 (by linarith [lt_of_not_ge hd])
    have hkprod : k * dist x c = t-a := div_mul_cancel₀ _ hd'.ne'
    let c' := c+(k:ℂ)*(x-c)
    have hc' : c'-c = (k:ℂ)*(x-c) := by
      dsimp [c']
      abel
    have hx' : x-c' = ((1-k:ℝ):ℂ)*(x-c) := by
      dsimp [c']
      push_cast
      ring
    refine ⟨c', ?_, ?_⟩
    · rw [dist_eq_norm, hc', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk₀,
        ← dist_eq_norm, hkprod]
    · rw [dist_eq_norm, hx', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hk₁), ← dist_eq_norm, sub_mul, one_mul, hkprod]
      linarith

theorem shrink_toward_containment (c x : ℂ) {t a h : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hh : 0 ≤ h) (hx : dist x c ≤ t+h) :
    ∃ c' : ℂ, Metric.closedBall c' a ⊆ Metric.closedBall c t ∧
      x ∈ Metric.closedBall c' (a+h) := by
  obtain ⟨c',hs,hx'⟩ := shrink_toward c x ha hat hh hx
  refine ⟨c', ?_, Metric.mem_closedBall.mpr hx'⟩
  intro z hz
  apply Metric.mem_closedBall.mpr
  linarith [dist_triangle z c' c, Metric.mem_closedBall.mp hz]

end GlobalOptimality

end
