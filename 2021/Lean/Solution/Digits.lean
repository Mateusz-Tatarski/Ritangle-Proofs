import Solution.Base

/-!
# Arithmetic for checking many inequalities together

A natural number stores a finite sequence in base 2^32. For each use of
addition we bound all column sums up to the requested index. In particular,
a carry can never turn an insufficient payment into a sufficient one.
-/
namespace Ritangle2021.Proof

abbrev radix : ℕ := 4294967296

def dropCols (w i : ℕ) := w >>> (32 * i)
def col (w i : ℕ) := dropCols w i % radix

theorem drop_succ (w i : ℕ) : dropCols w (i+1) = dropCols w i / radix := by
  unfold dropCols
  rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]

theorem col_shift (w i j : ℕ) : col (dropCols w i) j = col w (i+j) := by
  unfold col dropCols
  rw [Nat.left_distrib, Nat.shiftRight_add]

theorem col_add {x y i : ℕ} (h : ∀ j ≤ i, col x j + col y j < radix) :
    col (x+y) i = col x i + col y i := by
  have hv (k : ℕ) (hk : k ≤ i) : dropCols (x+y) k = dropCols x k + dropCols y k := by
    induction k with
    | zero => simp [dropCols]
    | succ k ih =>
      rw [drop_succ, ih (by omega), Nat.add_div (by decide), ite_eq_right, drop_succ, drop_succ]
      · rfl
      exact Nat.not_le.mpr (h k (by omega))
  unfold col at *
  rw [hv i le_rfl, Nat.add_mod, Nat.mod_eq_of_lt (h i le_rfl)]

theorem col_sum {α : Type} {l : List α} {f : α → ℕ} {i : ℕ}
    (h : ∀ j ≤ i, (l.map fun a => col (f a) j).sum < radix) :
    col (l.map f).sum i = (l.map fun a => col (f a) i).sum := by
  induction l generalizing i with
  | nil => simp [col, dropCols]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at *
    have ht (k : ℕ) (hk : k ≤ i) : col (l.map f).sum k = (l.map fun b => col (f b) k).sum :=
      ih (fun j hj => lt_of_le_of_lt (Nat.le_add_left _ _) (h j (by omega)))
    rw [col_add, ht i le_rfl]
    intro j hj
    rw [ht j hj]
    exact h j hj

/-- A single entry of a weighted incidence matrix. -/
def mark (w i : ℕ) := w <<< (32*i)

theorem col_mark {w : ℕ} (h : w < radix) (i j : ℕ) :
    col (mark w i) j = if i = j then w else 0 := by
  have aux (k : ℕ) : 2^(32*k) = radix^k := by rw [pow_mul]; rfl
  unfold col dropCols mark
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, aux, aux]
  have hp : 0 < radix := by decide
  rcases lt_trichotomy i j with hij|hij|hij
  · have hl : w * radix^i < radix^j :=
      calc w * radix^i < radix * radix^i := Nat.mul_lt_mul_of_pos_right h (by positivity)
           _ = radix^(i+1) := (pow_succ' _ _).symm
           _ ≤ radix^j := Nat.pow_le_pow_right hp hij
    rw [ite_eq_right hij.ne, Nat.div_eq_of_lt hl, Nat.zero_mod]
  · subst j
    rw [ite_eq_left rfl, Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt h]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hij
    rw [ite_eq_right hij.ne', hk, show j.succ + k = k+1+j by omega, pow_add, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity), pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]

end Ritangle2021.Proof
