import GlobalOptimality.PackedDiscrepancy

/-! # Partition of the packed centre checks

The row split permits independent kernel checks while retaining the
same Boolean predicate in the final discrepancy theorem. -/

namespace GlobalOptimality.MeshCount.Packed

def centreRows (m B g w low n K a d start length : ℕ) : Bool :=
  (List.range length).all fun r =>
    let i := start+r
    (List.range (i+1)).all fun j =>
      compare w n (counts m B g w (low+n-1) i j * K) low a d

theorem centreRows_join {m B g w low n K a d start len₁ len₂ : ℕ}
    (h₁ : centreRows m B g w low n K a d start len₁ = true)
    (h₂ : centreRows m B g w low n K a d (start+len₁) len₂ = true) :
    centreRows m B g w low n K a d start (len₁+len₂) = true := by
  refine List.all_eq_true.mpr ?_
  intro r hr
  have hr' := List.mem_range.mp hr
  by_cases h : r < len₁
  · exact List.all_eq_true.mp h₁ r (List.mem_range.mpr h)
  · have h' := List.all_eq_true.mp h₂ (r-len₁) (List.mem_range.mpr (by omega))
    dsimp only at h' ⊢
    rw [show start+len₁+(r-len₁) = start+r by omega] at h'
    exact h'

theorem centreRows_check {m B g w low n K a d : ℕ}
    (h : centreRows m B g w low n K a d 0 ((m+1)/2) = true) :
    checkBand m B g w low n K a d = true := by
  simpa only [checkBand, centreRows, zero_add] using h

end GlobalOptimality.MeshCount.Packed
