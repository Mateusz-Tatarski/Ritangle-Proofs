import GlobalOptimality.CertificateData
import GlobalOptimality.InitialTree

/-! # Packed preliminary comparisons

The records are in preorder. Tags 0 and 1 split at a middle or large radius,
respectively, and are followed by both children. Tag 2 gives an empty region.
Tag 3 gives a leaf with its lower bound followed by two rule records.
Rule tags follow the constructor order in `Initial.Rule`. A boundary rule
indexes `Columns.tariffs` from zero. The four arguments of a growth rule
occupy 32 bits each, most significant first.
-/

namespace GlobalOptimality.Initial
open Certificates

private def readRule (input : Blocks) : Option (Rule × Blocks) := do
  let (tag, w, rest) ← next input
  match tag with
  | 0 => if w == 0 then some (.basic, rest) else none
  | 1 =>
    let t ← Columns.tariffs[w]?
    return (.boundary t, rest)
  | 2 => if w == 0 then some (.forced, rest) else none
  | 3 => if w == 0 then some (.density, rest) else none
  | 4 => if w == 0 then some (.effective, rest) else none
  | 5 => return (.plain w, rest)
  | 6 =>
    if w ≥ 1 <<< 128 then none
    else
      let field := fun i : ℕ => (w >>> (32*i)) % (1 <<< 32)
      return (.grown (field 3) (field 2) (field 1) (field 0), rest)
  | 7 => if w == 0 then some (.collar, rest) else none
  | _ => none

private def readTree : ℕ → Blocks → Option (Tree × Blocks)
  | 0, _ => none
  | depth+1, input => do
    let (tag, w, rest) ← next input
    match tag with
    | 0 | 1 =>
      let (left, rest) ← readTree depth rest
      let (right, rest) ← readTree depth rest
      return (if tag == 0 then .mid w left right else .big w left right, rest)
    | 2 => if w == 0 then some (.empty, rest) else none
    | 3 =>
      let (a, rest) ← readRule rest
      let (b, rest) ← readRule rest
      return (.leaf w a b, rest)
    | _ => none

/-- Require exactly one complete tree. -/
def Tree.decode (input : Blocks) : Option Tree := do
  let (t, []) ← readTree (depthBound input) input | none
  return t

theorem resolvePacked {s : Small} {o : Outer} {l h : ℕ} (input : Blocks)
    (ht : (Tree.decode input).any (Tree.ok s o l h) = true) : Resolved s o := by
  obtain ⟨t, h⟩ := accepted ht
  exact resolve (t := t) h

end GlobalOptimality.Initial
