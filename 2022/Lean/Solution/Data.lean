import Problem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The vertices are numbered from 1 to 60. Vertex 0 represents the shore. -/
namespace Ritangle2022
deriving instance DecidableEq for Point
deriving instance DecidableEq for Peak

namespace Proof
def sites : List Peak := [
  ⟨⟨1,2⟩,27⟩,
  ⟨⟨1,27⟩,2⟩,
  ⟨⟨2,1⟩,27⟩,
  ⟨⟨2,17⟩,21⟩,
  ⟨⟨2,21⟩,17⟩,
  ⟨⟨2,27⟩,1⟩,
  ⟨⟨3,7⟩,26⟩,
  ⟨⟨3,10⟩,25⟩,
  ⟨⟨3,14⟩,23⟩,
  ⟨⟨3,23⟩,14⟩,
  ⟨⟨3,25⟩,10⟩,
  ⟨⟨3,26⟩,7⟩,
  ⟨⟨5,15⟩,22⟩,
  ⟨⟨5,22⟩,15⟩,
  ⟨⟨6,13⟩,23⟩,
  ⟨⟨6,23⟩,13⟩,
  ⟨⟨7,3⟩,26⟩,
  ⟨⟨7,18⟩,19⟩,
  ⟨⟨7,19⟩,18⟩,
  ⟨⟨7,26⟩,3⟩,
  ⟨⟨9,13⟩,22⟩,
  ⟨⟨9,22⟩,13⟩,
  ⟨⟨10,3⟩,25⟩,
  ⟨⟨10,25⟩,3⟩,
  ⟨⟨11,17⟩,18⟩,
  ⟨⟨11,18⟩,17⟩,
  ⟨⟨13,6⟩,23⟩,
  ⟨⟨13,9⟩,22⟩,
  ⟨⟨13,22⟩,9⟩,
  ⟨⟨13,23⟩,6⟩,
  ⟨⟨14,3⟩,23⟩,
  ⟨⟨14,23⟩,3⟩,
  ⟨⟨15,5⟩,22⟩,
  ⟨⟨15,22⟩,5⟩,
  ⟨⟨17,2⟩,21⟩,
  ⟨⟨17,11⟩,18⟩,
  ⟨⟨17,18⟩,11⟩,
  ⟨⟨17,21⟩,2⟩,
  ⟨⟨18,7⟩,19⟩,
  ⟨⟨18,11⟩,17⟩,
  ⟨⟨18,17⟩,11⟩,
  ⟨⟨18,19⟩,7⟩,
  ⟨⟨19,7⟩,18⟩,
  ⟨⟨19,18⟩,7⟩,
  ⟨⟨21,2⟩,17⟩,
  ⟨⟨21,17⟩,2⟩,
  ⟨⟨22,5⟩,15⟩,
  ⟨⟨22,9⟩,13⟩,
  ⟨⟨22,13⟩,9⟩,
  ⟨⟨22,15⟩,5⟩,
  ⟨⟨23,3⟩,14⟩,
  ⟨⟨23,6⟩,13⟩,
  ⟨⟨23,13⟩,6⟩,
  ⟨⟨23,14⟩,3⟩,
  ⟨⟨25,3⟩,10⟩,
  ⟨⟨25,10⟩,3⟩,
  ⟨⟨26,3⟩,7⟩,
  ⟨⟨26,7⟩,3⟩,
  ⟨⟨27,1⟩,2⟩,
  ⟨⟨27,2⟩,1⟩]

def sea (p : Point) : Peak := ⟨p,0⟩
def site (i : ℕ) := (sea ⟨0,0⟩ :: sites).getD i (sea ⟨0,0⟩)
def code (p : Peak) : ℕ := if p.c = 0 then 0 else sites.idxOf p + 1
/-- Minimum squared distances to a shore point, indexed by vertex. -/
def nearSq : List ℕ := [0, 666, 1, 666, 121, 49, 1, 424, 314, 194, 25, 9, 4, 153, 34, 193, 20, 424, 80, 65, 2, 149, 20, 314, 2, 61, 50, 193, 149, 8, 4, 194, 2, 153, 2, 121, 61, 13, 2, 80, 50, 13, 5, 65, 5, 49, 2, 34, 20, 8, 2, 25, 20, 4, 2, 9, 2, 4, 2, 1, 1]
def orderA : List ℕ := [54, 53, 49, 50, 46, 44, 41, 37, 42, 38, 34, 32, 30, 29, 24, 20, 6, 2, 12, 11, 10, 5, 14, 16, 22, 19, 18, 26, 25, 21, 15, 13, 4, 9, 8, 7, 1, 3, 17, 23, 31, 35, 33, 27, 28, 36, 40, 39, 43, 48, 56, 58, 52, 47, 45, 51, 55, 57, 59, 60]
def orderB : List ℕ := [32, 30, 29, 34, 38, 42, 37, 41, 44, 46, 50, 54, 53, 49, 56, 58, 60, 59, 57, 55, 51, 45, 47, 52, 48, 43, 39, 40, 36, 28, 27, 33, 35, 31, 23, 17, 3, 1, 7, 8, 9, 4, 13, 15, 21, 25, 26, 18, 19, 22, 24, 20, 16, 14, 5, 10, 11, 12, 2, 6]
def target : ℕ := 3006056821636
end Proof

def winningRoute : Route := ⟨⟨24,15⟩, Proof.orderA.map Proof.site, ⟨28,2⟩⟩
end Ritangle2022
