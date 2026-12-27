import Ritangle2023.Problem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lower bounds for the exact rational scores, independent of the witnesses. -/

namespace Ritangle2023
open Finset

variable {N : ℕ}

private def weight (s : Schedule N 10) (i : Fin N) : ℕ :=
  ∑ b, (b.val + 1) * s.playerWhites (i, b)

private theorem board_score (s : Schedule N 10) :
    QZ s = ∑ i, |1 - 4 * (weight s i : ℚ) / 330| := by
  norm_num [QZ, weight]

private theorem board_le_score (s : Schedule N 10) : QZ s ≤ Q s := by
  have hx : 0 ≤ QX s :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hy : 0 ≤ QY s := sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact le_add_of_nonneg_left (add_nonneg hx hy)

/-- Each integral board total misses 82.5 by at least half a point. -/
theorem twelve_lower (s : Schedule 12 10) : 4 / 55 ≤ Q s := by
  apply le_trans _ (board_le_score s)
  rw [board_score]
  calc
    (4 : ℚ) / 55 = ∑ _ : Fin 12, (1 : ℚ) / 165 := by norm_num
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases le_or_gt (weight s i) 82 with h | h
      · have hw : (weight s i : ℚ) ≤ 82 := by exact_mod_cast h
        apply le_trans _ (le_abs_self _)
        linarith
      · have hw : (83 : ℚ) ≤ weight s i := by
          exact_mod_cast (show 83 ≤ weight s i by omega)
        apply le_trans _ (neg_le_abs _)
        linarith

section Odd

variable (s : Schedule 11 10) (r : Round)

private def moved (p : Player 11 10) : ℕ :=
  if (s.opponent r p).2 ≠ p.2 then 1 else 0

private def whiteWeight (p : Player 11 10) : ℕ :=
  if s.white r p then p.2.val + 1 else 0

/-- If nobody leaves a board, the opponent involution pairs its eleven
players internally. Reindexing the number of Whites then gives twice that
number equal to eleven. -/
private theorem board_moves (h : Pairings s) (b : Fin 10) :
    1 ≤ ∑ i, moved s r (i, b) := by
  by_cases he : ∃ i, (s.opponent r (i, b)).2 ≠ b
  · obtain ⟨i, hi⟩ := he
    have hn : moved s r (i, b) ≤ ∑ j, moved s r (j, b) :=
      single_le_sum (f := fun j => moved s r (j, b)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [moved, hi] using hn
  have same (i : Fin 11) : (s.opponent r (i, b)).2 = b :=
    by_contra fun hn => he ⟨i, hn⟩
  let f (i : Fin 11) := (s.opponent r (i, b)).1
  let w (i : Fin 11) : ℕ := if s.white r (i, b) then 1 else 0
  have opp (i : Fin 11) : (f i, b) = s.opponent r (i, b) :=
    Prod.ext rfl (same i).symm
  have inv : Function.Involutive f := by
    intro i
    change (s.opponent r (f i, b)).1 = i
    rw [opp, h.1 r (i, b)]
  have colours (i : Fin 11) : w i + w (f i) = 1 := by
    have hn := (h.2.1 r (i, b)).2.1
    unfold w
    rw [opp]
    cases ha : s.white r (i, b) <;> cases hb : s.white r (s.opponent r (i, b)) <;>
      simp [ha, hb] at hn ⊢
  have reindex : ∑ i, w (f i) = ∑ i, w i := Equiv.sum_comp (inv.toPerm f) w
  have odd : (∑ i, w i) + (∑ i, w i) = 11 := by
    calc
      _ = ∑ i, (w i + w (f i)) := by rw [sum_add_distrib, reindex]
      _ = 11 := by simp [colours]
  omega

/-- Twice the White board number is at least the sum of the two board
numbers, with one extra unit whenever the boards differ. -/
private theorem game_weight (h : Pairings s) (p : Player 11 10) :
    (p.2.val + 1) + ((s.opponent r p).2.val + 1) + moved s r p ≤
      2 * (whiteWeight s r p + whiteWeight s r (s.opponent r p)) := by
  have hc := (h.2.1 r p).2.1
  have hp := (h.2.1 r p).2.2.2
  have hq := (h.2.1 r (s.opponent r p)).2.2.2
  rw [h.1 r p] at hq
  unfold moved whiteWeight
  cases ha : s.white r p <;> cases hb : s.white r (s.opponent r p) <;>
    simp [ha, hb] at hc hp hq ⊢ <;> split <;> omega

/-- Sum over players. Each game is counted from both ends. -/
private theorem round_weight (h : Pairings s) :
    305 ≤ ∑ p, whiteWeight s r p := by
  have hm : 10 ≤ ∑ p, moved s r p := by
    rw [Fintype.sum_prod_type_right]
    calc
      10 = ∑ _ : Fin 10, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun b _ => board_moves s r h b
  have total : ∑ p : Player 11 10, (p.2.val + 1) = 605 := by decide +kernel
  have reindex (g : Player 11 10 → ℕ) :
      ∑ p, g (s.opponent r p) = ∑ p, g p :=
    Equiv.sum_comp ((h.1 r).toPerm (s.opponent r)) g
  have hs := sum_le_sum (s := univ) (fun p _ => game_weight s r h p)
  rw [sum_add_distrib, sum_add_distrib, reindex (fun p => p.2.val + 1), total,
      ← mul_sum, sum_add_distrib, reindex] at hs
  omega

private theorem total_weight (h : Pairings s) : 915 ≤ ∑ i, weight s i := by
  calc
    915 = ∑ _ : Round, (305 : ℕ) := by decide +kernel
    _ ≤ ∑ r, ∑ p, whiteWeight s r p := sum_le_sum fun r _ => round_weight s r h
    _ = _ := by
      rw [sum_comm, Fintype.sum_prod_type]
      simp only [weight, Schedule.playerWhites, mul_sum, whiteWeight, mul_ite, mul_one, mul_zero]

/-- The total signed excess of the White board numbers forces this penalty. -/
theorem eleven_lower (h : Valid s) : 1 / 11 ≤ Q s := by
  apply le_trans _ (board_le_score s)
  rw [board_score]
  have hw : (915 : ℚ) ≤ ↑(∑ i, weight s i) := by exact_mod_cast total_weight s h.1
  rw [Nat.cast_sum] at hw
  have point (i : Fin 11) :
      2 * (weight s i : ℚ) ≤ 165 * |1 - 4 * (weight s i : ℚ) / 330| + 165 := by
    linarith [neg_le_abs (1 - 4 * (weight s i : ℚ) / 330)]
  have hs := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hs
  norm_num only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

end Odd
end Ritangle2023
