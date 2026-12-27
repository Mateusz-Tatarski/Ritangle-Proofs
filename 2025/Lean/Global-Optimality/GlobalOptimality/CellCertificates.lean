import GlobalOptimality.CertificateData
import GlobalOptimality.CellTrace

/-! # Packed subdivision trees

The records are in preorder. Tags 0 and 1 give a geometric or a price leaf.
Tag 2 gives a fork followed by its left and right subtrees. Each payload
is the original packed instruction word.
-/

namespace GlobalOptimality.Cells.Tree
open Certificates

private def read : ℕ → Blocks → Option (Tree × Blocks)
  | 0, _ => none
  | depth+1, input => do
    let (tag, w, rest) ← next input
    match tag with
    | 0 => return (.geo w, rest)
    | 1 => return (.price w, rest)
    | 2 =>
      let (left, rest) ← read depth rest
      let (right, rest) ← read depth rest
      return (.fork w left right, rest)
    | _ => none

/-- Require exactly one complete tree. -/
def decode (input : Blocks) : Option Tree := do
  let (t, []) ← read (depthBound input) input | none
  return t

theorem checked {j : Job} {p : Bool} {R : Reward} {s : State} (input : Blocks)
    (h : (decode input).any (fun t => t.check j p R s) = true) :
    ∃ t : Tree, t.check j p R s = true :=
  accepted h

end GlobalOptimality.Cells.Tree
