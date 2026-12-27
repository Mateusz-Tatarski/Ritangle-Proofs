import Problem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! Common geometry, finite sums and the values assigned to outermost balls. -/
namespace Ritangle2021.Proof

structure P where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Repr

structure Ball where
  p : P
  r : ℕ
  deriving DecidableEq, Repr

def dist2 (a b : P) : ℕ :=
  Nat.dist a.x b.x ^ 2 + Nat.dist a.y b.y ^ 2 + Nat.dist a.z b.z ^ 2

def fit (b : P) (a : Ball) : Prop :=
  0 < a.r ∧ a.r ≤ a.p.x ∧ a.p.x + a.r ≤ b.x ∧ a.r ≤ a.p.y ∧
    a.p.y + a.r ≤ b.y ∧ a.r ≤ a.p.z ∧ a.p.z + a.r ≤ b.z

def sep (a c : Ball) : Prop := (a.r + c.r)^2 ≤ dist2 a.p c.p

def good (a c : Ball) : Prop :=
  a.p ≠ c.p ∧ (sep a c ∨ dist2 a.p c.p ≤ Nat.dist a.r c.r ^ 2)

def value : ℕ → ℕ
  | 1 => 1
  | 2 => 10
  | 3 => 38
  | 4 => 103
  | 5 => 229
  | 6 => 446
  | 7 => 790
  | 8 => 1303
  | _ => 0

def score (l : List Ball) := (l.map fun a => value a.r).sum
def raw (l : List Ball) := (l.map fun a => a.r ^ 3).sum

theorem dist2_symm (a b : P) : dist2 a b = dist2 b a := by
  unfold dist2
  rw [Nat.dist_comm a.x, Nat.dist_comm a.y, Nat.dist_comm a.z]

theorem sep_symm {a b : Ball} (h : sep a b) : sep b a := by
  unfold sep at *
  rwa [dist2_symm, Nat.add_comm]

theorem good_symm {a b : Ball} (h : good a b) : good b a := by
  refine ⟨Ne.symm h.1, h.2.imp sep_symm ?_⟩
  rw [dist2_symm, Nat.dist_comm]
  exact id

theorem coord_le {a b : P} {r : ℕ} (h : dist2 a b ≤ r^2) :
    Nat.dist a.x b.x ≤ r ∧ Nat.dist a.y b.y ≤ r ∧ Nat.dist a.z b.z ≤ r := by
  unfold dist2 at h
  refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp <;> omega

theorem sum_mono {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_subset {α : Type} {l m : List α} {f : α → ℕ} (hn : l.Nodup) (h : l ⊆ m) :
    (l.map f).sum ≤ (m.map f).sum := by
  obtain ⟨t, hp, hs⟩ := hn.subperm h
  rw [(hp.map f).sum_eq.symm]
  clear hp hn h
  induction hs with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → ℕ) :
    (l.map fun a => (m.map (f a)).sum).sum =
    (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

def grid (b : P) : List P :=
  (List.range b.x).flatMap fun x =>
    (List.range b.y).flatMap fun y =>
      (List.range b.z).map fun z => ⟨x,y,z⟩

@[simp] theorem mem_grid {p b : P} : p ∈ grid b ↔ p.x < b.x ∧ p.y < b.y ∧ p.z < b.z := by
  cases p
  simp [grid]

theorem grid_nd (b : P) : (grid b).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun y _ => ?_, ?_⟩
    · apply List.Nodup.map_on _ List.nodup_range
      simp
    · apply List.nodup_range.imp
      intro a c h
      simp [Function.onFun, List.disjoint_iff_ne, h]
  · apply List.nodup_range.imp
    intro a c h
    simp [Function.onFun, List.disjoint_iff_ne, h]

end Ritangle2021.Proof

