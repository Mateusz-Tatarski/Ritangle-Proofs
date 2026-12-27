import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Rat.Floor

/-!
# Ritangle 2023, Stage 3 — Jamboree Pairings

All three tournaments have three rounds. In a player (i, b), the team
index 0 denotes A and the board index 0 denotes board 01.
https://mei.org.uk/resource/ritangle-2023/
-/

namespace Ritangle2023

abbrev Player (N B : ℕ) := Fin N × Fin B
abbrev Round := Fin 3

/-- Each player has exactly one opponent and one colour in each round. -/
structure Schedule (N B : ℕ) where
  opponent : Round → Player N B → Player N B
  white : Round → Player N B → Bool

variable {N B : ℕ}

def Schedule.meetings (s : Schedule N B) (i j : Fin N) : ℕ :=
  ∑ r, ∑ b, if (s.opponent r (i, b)).1 = j then 1 else 0

def Schedule.playerWhites (s : Schedule N B) (p : Player N B) : ℕ :=
  ∑ r, if s.white r p then 1 else 0

def Schedule.roundWhites (s : Schedule N B) (i : Fin N) (r : Round) : ℕ :=
  ∑ b, if s.white r (i, b) then 1 else 0

def Schedule.upFloats (s : Schedule N B) (p : Player N B) : ℕ :=
  ∑ r, if (s.opponent r p).2 < p.2 then 1 else 0

def Schedule.downFloats (s : Schedule N B) (p : Player N B) : ℕ :=
  ∑ r, if p.2 < (s.opponent r p).2 then 1 else 0

/-- An up-float plays a stronger opponent on the adjacent board and has White. -/
def Pairings (s : Schedule N B) : Prop :=
  (∀ r, Function.Involutive (s.opponent r)) ∧
  (∀ r p, let q := s.opponent r p
    q.1 ≠ p.1 ∧ s.white r q ≠ s.white r p ∧
      Nat.dist q.2.val p.2.val ≤ 1 ∧ (q.2 < p.2 → s.white r p = true)) ∧
  ∀ p, Function.Injective (fun r => (s.opponent r p).1)

def TeamBalance (s : Schedule N B) : Prop :=
  let target := (3 : ℚ) * B / (N - 1)
  (∀ i j, i ≠ j → s.meetings i j = ⌊target⌋₊ ∨ s.meetings i j = ⌈target⌉₊) ∧
  ∀ i, let w := ∑ r, s.roundWhites i r
    Nat.dist w (3 * B - w) ≤ 1

def BoardBalance (s : Schedule N B) : Prop :=
  (∀ r b, (∑ i, if (s.opponent r (i, b)).2 ≠ b then 1 else 0 : ℕ) ≤ 1) ∧
  ∀ p, s.upFloats p ≤ 1 ∧ s.downFloats p ≤ 1 ∧
    Nat.dist (s.playerWhites p) (3 - s.playerWhites p) ≤ 1

def Valid (s : Schedule N B) : Prop :=
  Pairings s ∧ TeamBalance s ∧ BoardBalance s

/-- Team colour imbalance, counted separately in each round. -/
def QX (s : Schedule N B) : ℚ :=
  ∑ i, ∑ r, let w := s.roundWhites i r
    (Nat.dist w (B - w) : ℚ)

/-- Difference between the team's up-floats and down-floats over all rounds. -/
def QY (s : Schedule N B) : ℚ :=
  ∑ i, let u := ∑ b, s.upFloats (i, b)
       let d := ∑ b, s.downFloats (i, b)
       (Nat.dist u d : ℚ)

/-- Weight each white game by the player's original one-based board number. -/
def QZ (s : Schedule N B) : ℚ :=
  ∑ i, let weighted := ∑ b, (b.val + 1) * s.playerWhites (i, b)
       |1 - 4 * (weighted : ℚ) / (3 * B * (B + 1))|

def Q (s : Schedule N B) : ℚ :=
  QX s + QY s + QZ s

def Optimal (s : Schedule N B) : Prop :=
  Valid s ∧ ∀ other : Schedule N B, Valid other → Q s ≤ Q other

/-- The example on page 1, indexed first by round and then by board.
Each pair is (White, Black). -/
def examplePairs : Round → Fin 4 → List (Fin 6 × Fin 6) :=
  let A : Fin 6 := 0
  let B : Fin 6 := 1
  let C : Fin 6 := 2
  let D : Fin 6 := 3
  let E : Fin 6 := 4
  let F : Fin 6 := 5
  ![![[ (D, C), (A, B), (F, E) ],
      [ (C, B), (F, A), (E, D) ],
      [ (E, A), (C, F), (B, D) ],
      [ (D, A), (F, B), (C, E) ]],
    ![[ (E, A), (C, F), (B, D) ],
      [ (A, E), (B, D), (F, C) ],
      [ (F, D), (B, E), (A, C) ],
      [ (D, C), (E, F), (A, B) ]],
    ![[ (B, E), (D, F), (C, A) ],
      [ (A, C), (E, B), (D, F) ],
      [ (F, B), (D, A), (C, E) ],
      [ (A, F), (E, D), (B, C) ]]]

def IsExample (s : Schedule 6 4) : Prop :=
  ∀ r b, ∀ game ∈ examplePairs r b,
    s.opponent r (game.1, b) = (game.2, b) ∧ s.white r (game.1, b) = true

/-- All four reported scores are in hundredths. Optimisation uses the
exact rational scores. Each White player identifies one game to submit. -/
def FinalQuestion (exampleScore total score11 score12 : ℤ)
    (eleven : Schedule 11 10) (twelve : Schedule 12 10) : Prop :=
  (∃ sample : Schedule 6 4, IsExample sample ∧ Valid sample ∧
    exampleScore = round (100 * Q sample)) ∧
  Optimal eleven ∧ Optimal twelve ∧
  total = round (100 * (Q eleven + Q twelve)) ∧
  score11 = round (100 * Q eleven) ∧ score12 = round (100 * Q twelve)

end Ritangle2023
