module

public import Ritangle2020.FourBounds
public import Ritangle2020.Cases

@[expose] public section

/-! Exclude repeated wall assignments in the square by counting the
four boundary intervals, including the one through the origin. -/
namespace Ritangle2020.ReducedGraph.OrderedArms
open Side Real
noncomputable section

variable {D : Dissection 1} {R : ReducedGraph D} (A : R.OrderedArms 4)
    (hwall : R.WallContact)

/-- Every interval has a basic lower bound. A repeated side costs more,
as does a gap of at least two side indices. -/
private def interval_bound (d : ℕ) (p : ℝ) : Prop :=
  √π / 2 ≤ p ∧ (d = 0 → √(π/2) ≤ p) ∧ (2 ≤ d → 1 ≤ p)

private theorem index_le (s : Side) : s.index ≤ 3 := by cases s <;> decide

private theorem index_eq {s t : Side} (h : s.index = t.index) : s = t := by
  cases s <;> cases t <;> simp_all [Side.index]

include hwall

private theorem interval_shared {i j : Fin 4} (hij : i < j) (he : A.side i = A.side j) :
    √(π/2) ≤ A.pair i j := by
  have h := A.pair_same_wall hwall hij he
  rw [show 2 * π * (1/4) = π/2 by ring] at h
  exact h

private theorem interval_long {i j : Fin 4} (hij : i < j)
    (h : (A.side i).index + 3 = (A.side j).index) (hs : j.val = i.val + 1) :
    1 ≤ A.pair i j := by
  have he : A.side i = bottom ∧ A.side j = left := by
    cases h₁ : A.side i <;> cases h₂ : A.side j <;> simp_all [Side.index]
  have ha : (A.between hwall hij).area = 1/4 := by
    rw [A.area_four hwall hij, hs, Nat.cast_add, Nat.cast_one]
    ring
  rw [← A.pair_eq hij]
  have h' := (A.between hwall hij).across_origin (A := 3/4)
    (by norm_num) (by rw [ha]; norm_num) (he.1 ▸ A.on i) (he.2 ▸ A.on j)
  refine le_trans ?_ h'
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_d2]

private theorem interval_forward {i j : Fin 4} (hij : i < j) (hs : j.val = i.val + 1) :
    interval_bound ((A.side j).index - (A.side i).index) (A.pair i j) := by
  have hm : (A.side i).index ≤ (A.side j).index := A.side_mono hij.le
  have hi := index_le (A.side i)
  have hj := index_le (A.side j)
  refine ⟨square_basic ▸ A.basic_pair hwall hij, ?_, ?_⟩
  · intro h
    exact A.interval_shared hwall hij (index_eq (by omega))
  · intro h
    by_cases he : (A.side i).index + 2 = (A.side j).index
    · exact A.opposite hwall hij he
    · exact A.interval_long hwall hij (by omega) hs

private theorem interval_wrap :
    interval_bound (4 - (A.side 3).index + (A.side 0).index) (A.pair 0 3) := by
  have hij : (0:Fin 4) < 3 := by decide
  have hm : (A.side 0).index ≤ (A.side 3).index := A.side_mono hij.le
  have hi := index_le (A.side 0)
  have hj := index_le (A.side 3)
  refine ⟨square_basic ▸ A.basic_pair hwall hij, by omega, ?_⟩
  intro h
  by_cases h₁ : (A.side 0).index = (A.side 3).index
  · apply le_trans _ (A.same hwall hij (index_eq h₁) (show 0 < (3:ℝ)/4 by norm_num) (by norm_num))
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d2]
  by_cases h₂ : (A.side 0).index + 1 = (A.side 3).index
  · apply le_trans _ (A.adjacent hwall hij h₂ (show 0 < (3:ℝ)/4 by norm_num) (by norm_num))
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d2]
  exact A.opposite hwall hij (by omega)

omit hwall in
private theorem interval_total {d₀ d₁ d₂ d₃ : ℕ} {p₀ p₁ p₂ p₃ : ℝ}
    (h₀ : interval_bound d₀ p₀) (h₁ : interval_bound d₁ p₁)
    (h₂ : interval_bound d₂ p₂) (h₃ : interval_bound d₃ p₃)
    (hd : d₀ + d₁ + d₂ + d₃ = 4) (hr : d₀ = 0 ∨ d₁ = 0 ∨ d₂ = 0) :
    √(π/2) + 1 + √π ≤ p₀ + p₁ + p₂ + p₃ := by
  have h : 2 ≤ d₀ ∨ 2 ≤ d₁ ∨ 2 ≤ d₂ ∨ 2 ≤ d₃ := by omega
  rcases hr with hr | hr | hr
  · have hs := h₀.2.1 hr
    rcases h with h | h | h | h
    · omega
    · linarith [h₁.2.2 h, h₂.1, h₃.1]
    · linarith [h₂.2.2 h, h₁.1, h₃.1]
    · linarith [h₃.2.2 h, h₁.1, h₂.1]
  · have hs := h₁.2.1 hr
    rcases h with h | h | h | h
    · linarith [h₀.2.2 h, h₂.1, h₃.1]
    · omega
    · linarith [h₂.2.2 h, h₀.1, h₃.1]
    · linarith [h₃.2.2 h, h₀.1, h₂.1]
  · have hs := h₂.2.1 hr
    rcases h with h | h | h | h
    · linarith [h₀.2.2 h, h₁.1, h₃.1]
    · linarith [h₁.2.2 h, h₀.1, h₃.1]
    · omega
    · linarith [h₃.2.2 h, h₀.1, h₁.1]

/-- Unless the four leaves lie on different sides, a zero index gap and
a gap of at least two indices force strict excess over the square minimum. -/
theorem square_repeat {e : ℝ} (H : A.PairLengths e)
    (hs : ¬ (A.side 0 = bottom ∧ A.side 1 = right ∧ A.side 2 = top ∧ A.side 3 = left)) :
    squareLength ≤ A.total R + e := by
  have h₀ : (A.side 0).index ≤ (A.side 1).index := A.side_mono (by decide)
  have h₁ : (A.side 1).index ≤ (A.side 2).index := A.side_mono (by decide)
  have h₂ : (A.side 2).index ≤ (A.side 3).index := A.side_mono (by decide)
  have h₃ := index_le (A.side 3)
  have hr : (A.side 1).index - (A.side 0).index = 0 ∨
      (A.side 2).index - (A.side 1).index = 0 ∨ (A.side 3).index - (A.side 2).index = 0 := by
    by_contra hn
    apply hs
    exact ⟨index_eq (show (A.side 0).index = 0 by omega),
      index_eq (show (A.side 1).index = 1 by omega),
      index_eq (show (A.side 2).index = 2 by omega),
      index_eq (show (A.side 3).index = 3 by omega)⟩
  have h := interval_total
    (A.interval_forward hwall (by decide : (0:Fin 4) < 1) rfl)
    (A.interval_forward hwall (by decide : (1:Fin 4) < 2) rfl)
    (A.interval_forward hwall (by decide : (2:Fin 4) < 3) rfl)
    (A.interval_wrap hwall) (by omega) hr
  rw [H.sum] at h
  exact (Ritangle2020.square_repeat h).le

end
end Ritangle2020.ReducedGraph.OrderedArms
