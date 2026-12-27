import Solution.Bridge
import Solution.Points

/-! # The five exterior problems

A group is a clique in the graph of conflicting outer balls. Its weight
can be collected at most once. The decoding test is part of the check on
every exterior candidate, so unused indices need no interpretation.
-/
namespace Ritangle2021.Proof

abbrev Group := ℕ × List ℕ

def key (a : Ball) : ℕ :=
  (((a.p.x-1)*17 + (a.p.y-1))*18 + (a.p.z-1))*2 + (a.r-1)

def unpack (i : ℕ) : Ball :=
  ⟨⟨i/612 + 1, (i/36)%17 + 1, (i/2)%18 + 1⟩, i%2+1⟩

def conflict (i j : ℕ) : Bool :=
  let a := unpack i
  let c := unpack j
  i != j && decide (dist2 a.p c.p < (a.r+c.r)^2)

def ticket (g : Group) := (g.2.map (mark g.1)).sum
def tally (gs : List Group) := (gs.map ticket).sum
def fee (gs : List Group) := (gs.map Prod.fst).sum

def checkEntry (c : P) (w : ℕ) (a : Ball) : Bool :=
  decide (dist2 a.p c < (a.r+8)^2) ||
    (decide (unpack (key a) = a) && decide (60 * value a.r ≤ col w (key a)))

def checkGroups (b c : P) (gs : List Group) : Bool :=
  decide (fee gs < 60*308) &&
  (gs.all fun g => testPairs conflict g.2) &&
  (List.range 8).all fun k =>
    (origins b (k+1)).all fun p => checkEntry c (tally gs) (atOrigin p (k+1))

end Ritangle2021.Proof
