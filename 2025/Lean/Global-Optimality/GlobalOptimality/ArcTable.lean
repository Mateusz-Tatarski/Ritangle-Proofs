module

public import GlobalOptimality.ArcTicks
public import GlobalOptimality.ArcArithmetic

@[expose] public section

namespace GlobalOptimality.MovingArc

def unhit (s : Finset ℕ) (a : TickInterval) : Bool :=
  decide (¬ ∃ j ∈ s, a.1 ≤ j ∧ j ≤ a.2)

def weight (xs : List TickInterval) (j : ℕ) : ℕ :=
  xs.countP fun a => decide (a.1 ≤ j ∧ j ≤ a.2)

def step (xs : List TickInterval) (gap : ℕ) (dp : List ℕ) (j : ℕ) : List ℕ :=
  max (dp.getD 0 0) (weight xs j + dp.getD (gap-1) 0) :: dp

/-- The kernel evaluates the recurrence by storing the prefix values in
reverse order. An index before tick zero contributes zero. -/
def table (xs : List TickInterval) (gap n : ℕ) : List ℕ :=
  (List.range n).foldl (step xs gap) []

theorem table_eq (xs : List TickInterval) (gap n i : ℕ) :
    (table xs gap n).getD i 0 = tickDP (weight xs) gap (n-i) := by
  induction n generalizing i with
  | zero => simp [table, tickDP]
  | succ n ih =>
    have he : table xs gap (n+1) = step xs gap (table xs gap n) n := by
      simp [table, List.range_succ, List.foldl_append]
    rw [he]
    cases i with
    | zero =>
      simp only [step, List.getD_cons_zero, Nat.sub_zero, ih, tickDP]
    | succ i =>
      simpa [step] using ih i

def dpMissed (gap n : ℕ) (xs : List TickInterval) : ℕ :=
  xs.length - (table xs gap n).getD 0 0

theorem weight_bound (s : Finset ℕ) (xs : List TickInterval) :
    xs.length ≤ xs.countP (unhit s) + ∑ j ∈ s, weight xs j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h : (1:ℕ) ≤ (if unhit s a then 1 else 0) +
        ∑ j ∈ s, if a.1 ≤ j ∧ j ≤ a.2 then 1 else 0 := by
      split
      · omega
      · rename_i hh
        simp [unhit] at hh
        obtain ⟨j,hj,h⟩ := hh
        have h' := Finset.single_le_sum (f := fun j => if a.1 ≤ j ∧ j ≤ a.2 then 1 else 0)
          (fun j _ => Nat.zero_le _) hj
        rw [ite_eq_left h] at h'
        omega
    simp only [List.length_cons, List.countP_cons, weight, decide_eq_true_eq,
      Finset.sum_add_distrib] at ih ⊢
    omega

theorem dpMissed_sound {gap n : ℕ} {s : Finset ℕ} (hs : Spaced gap s)
    (hg : 0 < gap) (hb : ∀ j ∈ s, j < n) (xs : List TickInterval) :
    dpMissed gap n xs ≤ xs.countP (unhit s) := by
  have h := (weight_bound s xs).trans
    (Nat.add_le_add_left (tickDP_upper _ hg n s hs hb) _)
  unfold dpMissed
  rw [table_eq, Nat.sub_zero]
  omega

end GlobalOptimality.MovingArc
