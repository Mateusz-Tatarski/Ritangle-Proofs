import GlobalOptimality.PackedTree

/-! # Balanced offset sums through radius 900

A tree of height ten includes all 901 nonnegative coordinate offsets.
It avoids constructing a long sequence of partially summed large integers.
-/

namespace GlobalOptimality.MeshCount.Packed

def wideRows (m B g w low n K a d start length : Nat) : Bool :=
  (List.range length).all fun r =>
    let i := start+r
    (List.range (i+1)).all fun j =>
      Fast.compare w n (treeCounts m B g w (low+n-1) i j 10 * K) low a d

theorem wideRows_eq (m B g w low n K a d start length : ℕ) (hh : B+1 ≤ 1024) (hl : start+length ≤ m) :
    wideRows m B g w low n K a d start length =
      centreRows m B g w low n K a d start length := by
  apply Bool.eq_iff_iff.mpr
  simp only [wideRows, centreRows, List.all_eq_true, List.mem_range]
  constructor
  · intro h r hr j hj
    have h' := h r hr j hj
    rw [treeCounts_eq _ _ _ _ _ _ _ 10 hh (by omega) (by omega)] at h'
    exact h'
  · intro h r hr j hj
    rw [treeCounts_eq _ _ _ _ _ _ _ 10 hh (by omega) (by omega)]
    exact h r hr j hj

theorem wideRows_join {m B g w low n K a d start len₁ len₂ : ℕ}
    (h₁ : wideRows m B g w low n K a d start len₁ = true)
    (h₂ : wideRows m B g w low n K a d (start+len₁) len₂ = true) :
    wideRows m B g w low n K a d start (len₁+len₂) = true := by
  refine List.all_eq_true.mpr ?_
  intro r hr
  have hr' := List.mem_range.mp hr
  by_cases h : r < len₁
  · exact List.all_eq_true.mp h₁ r (List.mem_range.mpr h)
  · have h' := List.all_eq_true.mp h₂ (r-len₁) (List.mem_range.mpr (by omega))
    dsimp only at h' ⊢
    rw [show start+len₁+(r-len₁) = start+r by omega] at h'
    exact h'

end GlobalOptimality.MeshCount.Packed
