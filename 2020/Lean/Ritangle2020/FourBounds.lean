module

public import Ritangle2020.TreeEstimates

@[expose] public section

/-! Lengths of the four boundary intervals and the two diagonals.
Here a degree-four junction is represented by a connector of length zero. -/
namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Side Real
noncomputable section

variable {a : ℝ} {D : Dissection a} {R : ReducedGraph D} (A : R.OrderedArms 4)

def Paired : Prop :=
  (A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) ∨
  (A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2)

structure PairLengths (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  paired : A.Paired
  length : ∀ i j, A.pair i j = A.len i + A.len j + (if A.branch i = A.branch j then 0 else e)
  diff : A.branch 0 = A.branch 2 → e = 0
  chord : ∀ i j, √(((A.branch i).val 0-(A.branch j).val 0)^2 +
    ((A.branch i).val 1-(A.branch j).val 1)^2) ≤ e

theorem star_lengths (x : R.InteriorVertex) (hx : ∀ i, A.branch i = x) : A.PairLengths 0 where
  nonneg := le_rfl
  paired := Or.inl ⟨(hx 0).trans (hx 1).symm,(hx 2).trans (hx 3).symm⟩
  length := by simp [pair,hx]
  diff := fun _ => rfl
  chord := by simp [hx]

theorem double_lengths {x y : R.InteriorVertex} {c : R.Path}
    (hbranch : ∀ i, A.branch i = x ∨ A.branch i = y) (hp : A.Paired)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hd : A.branch 0 ≠ A.branch 2) : A.PairLengths B.P.length where
  nonneg := B.P.length_nonneg
  paired := hp
  length := by simp [pair,hL]
  diff := fun h => (hd h).elim
  chord := by
    have h := B.P.chord
    rw [Curve.x₀,Curve.x₁,Curve.y₀,Curve.y₁,B.start,B.finish] at h
    intro i j
    rcases hbranch i with hi|hi <;> rcases hbranch j with hj|hj <;> rw [hi,hj]
    · simpa using B.P.length_nonneg
    · rw [← neg_sub (y.val 0) (x.val 0),← neg_sub (y.val 1) (x.val 1),neg_sq,neg_sq]
      exact h
    · exact h
    · simpa using B.P.length_nonneg

variable {A} {e : ℝ} (H : A.PairLengths e)

include H in
theorem PairLengths.upper (i j : Fin 4) : A.pair i j ≤ A.len i + A.len j + e := by
  rw [H.length]
  split
  · exact add_le_add_right H.nonneg _
  · exact le_rfl

include H in
theorem PairLengths.sum :
    A.pair 0 1 + A.pair 1 2 + A.pair 2 3 + A.pair 0 3 = 2*(A.total R + e) := by
  rw [H.length,H.length,H.length,H.length,A.len_sum_four]
  rcases H.paired with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [ite_eq_left h₁,ite_eq_left h₂,← h₁,← h₂]
    split
    · rw [H.diff (by assumption)]
      ring
    · ring
  · rw [ite_eq_left h₁,ite_eq_left h₂,← h₁,← h₂]
    split
    · rename_i h
      rw [H.diff (h.trans h₂),ite_eq_left h.symm]
      ring
    · rw [ite_eq_right (Ne.symm (by assumption))]
      ring

include H in
theorem PairLengths.diagonals :
    A.pair 0 2 + A.pair 1 3 ≤ A.total R + e + e := by
  rw [A.len_sum_four]
  linarith [H.upper 0 2,H.upper 1 3]

theorem PairLengths.first (h : A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) :
    A.pair 0 1 + A.pair 2 3 + e = A.total R + e := by
  rw [A.pair_same h.1,A.pair_same h.2,A.len_sum_four]
  ring

theorem PairLengths.second (h : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) :
    A.pair 0 3 + A.pair 1 2 + e = A.total R + e := by
  rw [A.pair_same h.1,A.pair_same h.2,A.len_sum_four]
  ring


