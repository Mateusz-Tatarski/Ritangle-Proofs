import Solution.Data
import Mathlib.Data.Nat.Dist

/-! Geometry in integer coordinates and the graph of feasible legs. -/
namespace Ritangle2022.Proof

abbrev Edge := ℕ × ℕ
/-- Squared distance and sum of height indices. -/
abbrev Key := ℕ × ℕ
def d2 (a b : Point) := Nat.dist a.x b.x ^ 2 + Nat.dist a.y b.y ^ 2
def raw (a b : Peak) : Key := (d2 a.point b.point, a.c + b.c)
def canRun (a b : Peak) := decide (Nat.dist a.c b.c ^ 2 ≤ 16 * d2 a.point b.point)
def edge (i j : ℕ) : Edge := if i ≤ j then (i,j) else (j,i)
def key (e : Edge) : Key :=
  if e.1 = 0 then (nearSq.getD e.2 0, (site e.2).c)
  else raw (site e.1) (site e.2)

def vertices := List.range' 1 60
def usable (e : Edge) := e.1 == 0 || canRun (site e.1) (site e.2)
def graph : List Edge :=
  (0 :: vertices).flatMap fun i =>
    (vertices.filter fun j => decide (i < j) && usable (i,j)).map fun j => (i,j)

def path {α β : Type} (f : α → α → β) (a : α) (l : List α) (b : α) : List β :=
  match l with
  | [] => [f a b]
  | x :: xs => f a x :: path f x xs b

def tour (l : List ℕ) := path edge 0 l 0
def first := tour orderA
def second := tour orderB

def scale : ℕ := 1000000000

/-- Floor of 10^9 times the horizontal distance. -/
def root (d : ℕ) := Nat.sqrt (d*scale*scale)
def lower (k : Key) : ℕ :=
  let t := root k.1
  16*t + min (4*t) (scale*k.2)
def weight (e : Edge) := lower (key e)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_size : first.length = 61 ∧ first.Nodup := by decide +kernel
theorem second_size : second.length = 61 ∧ second.Nodup := by decide +kernel
theorem same_keys : (second.map key).Perm (first.map key) := by
  apply List.isPerm_iff.mp
  decide +kernel

theorem score_sum : (first.map weight).sum = 3006056820416 := by decide +kernel

end Ritangle2022.Proof
