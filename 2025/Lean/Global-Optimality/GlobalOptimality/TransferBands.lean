import GlobalOptimality.CellIntervals

/-! # Finite tables for direction-dependent edge transfers

A table is a decision tree in the two endpoint counts and a direction
index. Its leaves use millionths of a third of a site, with 2000000
encoding zero. An upper estimate for each endpoint may be used when
reserving a fraction of the corresponding corner angle.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 700000

inductive Rates where
  | leaf (c : ℕ)
  | first (i : ℕ) (lo hi : Rates)
  | second (i : ℕ) (lo hi : Rates)
  | slope (i : ℕ) (lo hi : Rates)

namespace Rates

def valid : Rates → Bool
  | .leaf k => decide (k ≤ 4000000)
  | .first _ a b | .second _ a b | .slope _ a b => a.valid && b.valid

def get (x y d : ℕ) : Rates → ℕ
  | .leaf k => k
  | .first i a b => if x ≤ i then a.get x y d else b.get x y d
  | .second i a b => if y ≤ i then a.get x y d else b.get x y d
  | .slope i a b => if d ≤ i then a.get x y d else b.get x y d

theorem bounded (t : Rates) (ht : t.valid = true) (x y d : ℕ) :
    t.get x y d ≤ 4000000 := by
  induction t with
  | leaf k => simpa [get,valid] using ht
  | first i a b ih ih' | second i a b ih ih' | slope i a b ih ih' =>
    simp only [valid,Bool.and_eq_true] at ht
    rw [get]
    split
    · exact ih ht.1
    exact ih' ht.2

def evaluate (x y d : ℕ) (t : Rates) : ℝ := (t.get x y d:ℝ) - 2000000

structure Query where
  x : ℕ
  y : ℕ
  penalty : ℕ
  pos : Bool
  neg : Bool

def Query.eval (q : Query) (u v k : ℕ) : ℕ :=
  let cost := q.penalty * (q.x-u+(q.y-v))
  let left := if q.pos then k else 0
  let right := if q.neg then 4000000-k else 0
  max left right - cost

def best (q : Query) : Rates → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .leaf k, _,u,_,v,_,_ => q.eval u v k
  | .first i a b, l,u,t,v,d,e =>
    if u ≤ i then best q a l u t v d e else
    if i < l then best q b l u t v d e else
    max (best q a l i t v d e) (best q b (i+1) u t v d e)
  | .second i a b, l,u,t,v,d,e =>
    if v ≤ i then best q a l u t v d e else
    if i < t then best q b l u t v d e else
    max (best q a l u t i d e) (best q b l u (i+1) v d e)
  | .slope i a b, l,u,t,v,d,e =>
    if e ≤ i then best q a l u t v d e else
    if i < d then best q b l u t v d e else
    max (best q a l u t v d i) (best q b l u t v (i+1) e)

variable {q : Query} {x y z l u t v d e : ℕ}

private theorem monotone (q : Query) {x y u v k : ℕ} (hx : x ≤ u) (hy : y ≤ v) :
    q.eval x y k ≤ q.eval u v k := by
  unfold Query.eval
  apply Nat.sub_le_sub_left
  exact Nat.mul_le_mul_left _ (by omega)

theorem best_bound (a : Rates)
    (h₁ : l ≤ x) (h₂ : x ≤ u) (h₃ : t ≤ y) (h₄ : y ≤ v) (h₅ : d ≤ z) (h₆ : z ≤ e) :
    q.eval x y (a.get x y z) ≤ a.best q l u t v d e := by
  induction a generalizing l u t v d e with
  | leaf k => exact monotone q h₂ h₄
  | first i a b ia ib =>
    rw [best,get]
    split_ifs <;> first
      | omega
      | exact ia (by omega) (by omega) h₃ h₄ h₅ h₆
      | exact ib (by omega) (by omega) h₃ h₄ h₅ h₆
      | exact le_max_of_le_left (ia (by omega) (by omega) h₃ h₄ h₅ h₆)
      | exact le_max_of_le_right (ib (by omega) (by omega) h₃ h₄ h₅ h₆)
  | second i a b ia ib =>
    rw [best,get]
    split_ifs <;> first
      | omega
      | exact ia h₁ h₂ (by omega) (by omega) h₅ h₆
      | exact ib h₁ h₂ (by omega) (by omega) h₅ h₆
      | exact le_max_of_le_left (ia h₁ h₂ (by omega) (by omega) h₅ h₆)
      | exact le_max_of_le_right (ib h₁ h₂ (by omega) (by omega) h₅ h₆)
  | slope i a b ia ib =>
    rw [best,get]
    split_ifs <;> first
      | omega
      | exact ia h₁ h₂ h₃ h₄ (by omega) (by omega)
      | exact ib h₁ h₂ h₃ h₄ (by omega) (by omega)
      | exact le_max_of_le_left (ia h₁ h₂ h₃ h₄ (by omega) (by omega))
      | exact le_max_of_le_right (ib h₁ h₂ h₃ h₄ (by omega) (by omega))

def allow (q : Query) (l t d e : ℕ) (a : Rates) (axis : Bool) : ℕ :=
  let zero := if axis || l ≤ q.y then 2000000 else 0
  max zero (a.best q l q.x t q.y d e)

theorem price (a : Rates) {axis : Bool} {j : ℝ}
    (h₁ : l ≤ x) (h₂ : x ≤ q.x) (h₃ : t ≤ y) (h₄ : y ≤ q.y)
    (h₅ : d ≤ z) (h₆ : z ≤ e)
    (h : (j = 0 ∧ (axis = true ∨ x = y)) ∨
      (q.pos = true ∧ j = a.evaluate x y z) ∨ (q.neg = true ∧ j = -a.evaluate x y z)) :
    j ≤ (a.allow q l t d e axis:ℝ)-2000000+
      q.penalty*((q.x:ℝ)-x+((q.y:ℝ)-y)) := by
  let P := q.penalty*(q.x-x+(q.y-y))
  let U := a.allow q l t d e axis
  have hp : (P:ℝ) = q.penalty*((q.x:ℝ)-x+((q.y:ℝ)-y)) := by
    unfold P
    push_cast [Nat.cast_sub h₂,Nat.cast_sub h₄]
    rfl
  rw [← hp]
  have hb : q.eval x y (a.get x y z) ≤ U :=
    le_trans (best_bound a h₁ h₂ h₃ h₄ h₅ h₆) (le_max_right _ _)
  unfold Query.eval at hb
  dsimp only at hb
  rcases h with ⟨rfl,h⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · have ht : axis || decide (l ≤ q.y) := by
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact h.imp_right (fun he => by omega)
    have hu : 2000000 ≤ U := by simp [U,allow,ht]
    have hu' : 2000000 ≤ (U:ℝ) := by exact_mod_cast hu
    change 0 ≤ (U:ℝ)-2000000+P
    linarith
  · rw [ite_eq_left h] at hb
    have hu : a.get x y z ≤ U+P := by unfold P;omega
    have hu' : (a.get x y z:ℝ) ≤ U+(P:ℝ) := by exact_mod_cast hu
    change (a.get x y z:ℝ)-2000000 ≤ (U:ℝ)-2000000+P
    linarith
  rw [ite_eq_left h] at hb
  have hu : 4000000 ≤ a.get x y z + U+P := by unfold P;omega
  have hu' : 4000000 ≤ (a.get x y z:ℝ)+U+P := by exact_mod_cast hu
  change -((a.get x y z:ℝ)-2000000) ≤ (U:ℝ)-2000000+P
  linarith

end Rates
end
end GlobalOptimality.Cells
