import Mathlib.Data.Nat.Basic

/-! # Packed certificate data

Each block is a byte count and a big-endian natural number. The count preserves
leading zeroes. A record consists of a one-byte tag, a byte count and a
nonempty payload. A count of 255 introduces a two-byte count instead.
Records can straddle blocks.
-/

namespace GlobalOptimality.Certificates

abbrev Blocks := List (ℕ × ℕ)

/-- Read a nonempty prefix, returning its value and the unread suffix. -/
private def take (n : ℕ) : Blocks → Option (ℕ × Blocks)
  | [] => none
  | (k, x) :: rest => do
    if k == 0 || k > 512 || x ≥ 1 <<< (8*k) then none
    else if n < k then
      let shift := 8*(k-n)
      return (x >>> shift, (k-n, x % (1 <<< shift)) :: rest)
    else if n == k then return (x, rest)
    else
      let (y, tail) ← take (n-k) rest
      return ((x <<< (8*(n-k))) + y, tail)

/-- Read one tagged natural number. Reject truncated records and zero lengths. -/
def next (input : Blocks) : Option (ℕ × ℕ × Blocks) := do
  let (header, rest) ← take 2 input
  let size := header % 256
  let (n, rest) ← if size == 255 then take 2 rest else some (size, rest)
  if n == 0 then none
  else
    let (value, tail) ← take n rest
    return (header >>> 8, value, tail)

/-- Every node uses at least one byte, so this bounds the depth of any tree. -/
def depthBound (input : Blocks) : ℕ := 512 * input.length

theorem accepted {α : Type} {t : Option α} {check : α → Bool}
    (h : t.any check = true) : ∃ a, check a = true := by
  cases t with
  | none => cases h
  | some a => exact ⟨a, h⟩

end GlobalOptimality.Certificates
