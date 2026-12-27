module

public import Ritangle2020.FourBounds

@[expose] public section

/-! Four leaves on at most three walls in the rectangle of width two,
with at least one horizontal wall vacant. -/

namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Real Side
noncomputable section

/-- An interval gets the stronger estimate when its ends are on the same
wall, on opposite vertical walls, or on adjacent walls with three quarter
areas between the two parameters. -/
private def bonus (i j : Side) (long : Bool) : ℕ :=
  if i = j ∨ (i = right ∧ j = left) ∨ (long = true ∧ i.index + 1 = j.index) then 1 else 0

private theorem bonus_count (i j k l : Side)
    (hij : i.index ≤ j.index) (hjk : j.index ≤ k.index) (hkl : k.index ≤ l.index)
    (hs : (i ≠ bottom ∧ j ≠ bottom ∧ k ≠ bottom ∧ l ≠ bottom) ∨
      (i ≠ top ∧ j ≠ top ∧ k ≠ top ∧ l ≠ top)) :
    2 ≤ bonus i j false + bonus j k false + bonus k l false + bonus i l true := by
  revert hij hjk hkl hs
  cases i <;> cases j <;> cases k <;> cases l <;> decide

variable {D : Dissection 2} {R : ReducedGraph D} (A : R.OrderedArms 4)
  (hwall : R.WallContact)

include hwall in
private theorem interval_estimate {i j : Fin 4} (hij : i < j)
    (hs : (∀ i, A.side i ≠ bottom) ∨ (∀ i, A.side i ≠ top))
    (long : Bool) (hl : long = true → i = 0 ∧ j = 3) :
    5/4 + (bonus (A.side i) (A.side j) long : ℝ)/2 ≤ A.pair i j := by
  unfold bonus
  split
  · rename_i h
    norm_num
    rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h' := A.pair_same_wall hwall hij h
      rw [show 2*π*(2/4) = π by ring] at h'
      linarith [sqrt_pi_bounds.1]
    · linarith [A.pair_horizontal hwall hij h₁ h₂]
    · obtain ⟨rfl,rfl⟩ := hl h₁
      have h' := A.adjacent hwall hij h₂ (b := 3/2) (by norm_num) (by norm_num)
      have h'' : √π ≤ √(π*(3/2)) := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
      linarith [sqrt_pi_bounds.1]
  · rename_i hn
    norm_num
    have h : √(π*(2/4)) ≤ A.pair i j := by
      have hm := A.side_mono hij.le
      have hi : A.side i ≠ A.side j := fun he => hn (Or.inl he)
      rcases eq_or_ne ((A.side i).index + 1) (A.side j).index with h|h
      · exact A.pair_corner hwall hij h
      have h' : A.side i = bottom ∧ A.side j = left := by
        have h'' : A.side i ≠ bottom ∨ A.side j ≠ top := hs.imp (· i) (· j)
        cases e₁ : A.side i <;> cases e₂ : A.side j <;>
          simp [e₁,e₂,index] at hm hi h h'' hn ⊢
      exact A.across hwall hij h'.1 h'.2
    rw [show π*(2/4) = π/2 by ring] at h
    linarith [sqrt_half_pi_bounds.1]

/-- A vacant horizontal wall forces a total length of at least three. -/
theorem missing_horizontal (hwall : R.WallContact) {e : ℝ} (H : A.PairLengths e)
    (hs : (∀ i, A.side i ≠ bottom) ∨ (∀ i, A.side i ≠ top)) :
    wideLength ≤ A.total R + e := by
  have hn := bonus_count (A.side 0) (A.side 1) (A.side 2) (A.side 3)
    (A.side_mono (by decide)) (A.side_mono (by decide)) (A.side_mono (by decide))
    (hs.imp (fun h => ⟨h 0,h 1,h 2,h 3⟩) (fun h => ⟨h 0,h 1,h 2,h 3⟩))
  have hc : (2:ℝ) ≤ (bonus (A.side 0) (A.side 1) false : ℝ) +
      bonus (A.side 1) (A.side 2) false + bonus (A.side 2) (A.side 3) false +
      bonus (A.side 0) (A.side 3) true := by exact_mod_cast hn
  have h₁ := A.interval_estimate hwall (by decide : (0 : Fin 4) < 1) hs false (by decide)
  have h₂ := A.interval_estimate hwall (by decide : (1 : Fin 4) < 2) hs false (by decide)
  have h₃ := A.interval_estimate hwall (by decide : (2 : Fin 4) < 3) hs false (by decide)
  have h₄ := A.interval_estimate hwall (by decide : (0 : Fin 4) < 3) hs true (by decide)
  linarith [H.sum,wide_bounds.2]

end
end Ritangle2020.ReducedGraph.OrderedArms
