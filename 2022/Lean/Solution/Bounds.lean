import Solution.Reduction

/-! The scaled integers bound the true costs even if distances are irrational.
A leg contributes at most 20 units of error at scale 10^9. -/
namespace Ritangle2022.Proof

theorem root_bounds (d : ℕ) :
    (root d : ℝ) ≤ scale * Real.sqrt (d : ℝ) ∧
    (scale : ℝ) * Real.sqrt (d : ℝ) ≤ (root d : ℝ) + 1 := by
  have h₁ : (root d : ℝ)^2 ≤ (d : ℝ) * scale * scale := by
    exact_mod_cast Nat.sqrt_le' (d * scale * scale)
  have h₂ : (d : ℝ) * scale * scale < ((root d : ℝ) + 1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (d * scale * scale)
  have h : ((scale : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) * scale * scale := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [h]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h]
    exact h₂.le

theorem lower_bounds (k : Key) :
    (lower k : ℝ) ≤ scale * value k ∧ (scale : ℝ) * value k ≤ (lower k : ℝ) + 20 := by
  obtain ⟨hl,hu⟩ := root_bounds k.1
  simp only [lower, value, Nat.cast_add, Nat.cast_mul, Nat.cast_min, Nat.cast_ofNat]
  rw [mul_add, mul_min_of_nonneg _ _ (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)]
  constructor
  · exact add_le_add (by linarith) (min_le_min (by linarith) le_rfl)
  · have hm : min ((scale:ℝ) * (4 * Real.sqrt (k.1:ℝ))) ((scale:ℝ)*k.2) ≤
        min (4 * (root k.1:ℝ)) ((scale:ℝ)*k.2) + 4 := by
      rcases le_total (4 * (root k.1:ℝ)) ((scale:ℝ)*k.2) with h|h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
    linarith

noncomputable def score (es : List Edge) := ((es.map key).map value).sum

theorem score_bounds (es : List Edge) :
    ((es.map weight).sum : ℝ) ≤ scale * score es ∧
    (scale : ℝ) * score es ≤ ((es.map weight).sum : ℝ) + 20 * es.length := by
  unfold score
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : (weight e : ℝ) ≤ scale * value (key e) ∧
        (scale : ℝ) * value (key e) ≤ (weight e : ℝ) + 20 := lower_bounds (key e)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, Nat.cast_add]
    constructor <;> linarith

theorem first_bounds : (3006056820416 : ℝ) ≤ 1000000000 * score first ∧
    (1000000000 : ℝ) * score first ≤ target := by
  have h := score_bounds first
  rw [score_sum, first_size.1] at h
  norm_num [scale,target] at h ⊢
  exact h

theorem best_score {l : List ℕ} (hl : l.Perm vertices) (hs : tour l ⊆ graph) :
    score first ≤ score (tour l) := by
  rcases dichotomy hl hs with h|h
  · exact ((h.map value).sum_eq.symm).le
  · have h1 := (score_bounds (tour l)).1
    have h2 := first_bounds.2
    have h3 : (target : ℝ) ≤ (((tour l).map weight).sum : ℝ) := Nat.cast_le.mpr h
    norm_num only [scale] at h1
    linarith

theorem shortest (r : Route) (h : Valid speeds r) :
    seconds speeds winningRoute ≤ seconds speeds r := by
  rw [winning_time]
  exact (mul_le_mul_of_nonneg_left (best_score (perm_codes h) (tour_subgraph h))
    (by norm_num : (0:ℝ) ≤ 125/4)).trans (cost_reduction h)

theorem time_interval :
    (93939275638 : ℝ) / 1000000 ≤ seconds speeds winningRoute ∧
    seconds speeds winningRoute ≤ (93939275676125 : ℝ) / 1000000000 := by
  rw [winning_time]
  have h := first_bounds
  unfold score target at h
  norm_num only at h
  constructor <;> linarith

theorem rounded : round (100 * seconds speeds winningRoute) = 9393928 := by
  rw [round_eq_iff, Set.mem_Ico]
  norm_num
  constructor <;> linarith [time_interval]

end Ritangle2022.Proof
