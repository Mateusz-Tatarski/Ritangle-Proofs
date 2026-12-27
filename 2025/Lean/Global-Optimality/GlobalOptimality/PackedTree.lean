import GlobalOptimality.PackedGroups
import GlobalOptimality.PackedArithmetic

/-! # Balanced construction of packed offset sums

All terms in a branch share a minimum exponent. Factoring that exponent
out before adding avoids retaining a full-size shifted integer per site. -/

namespace GlobalOptimality.MeshCount.Packed
open Finset

theorem sparse_eq (w m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (h s : ℕ) :
    pulse w (f s) * sparse w m f h s =
      ∑ k ∈ range (2^h), if s+k < m then pulse w (f (s+k)) else 0 := by
  induction h generalizing s with
  | zero => simp [sparse]
  | succ h ih =>
    rw [sparse, pow_succ, mul_two, sum_range_add]
    dsimp only
    rw [mul_add, ih]
    have h1 : pulse w (f s) * (sparse w m f h (s+2^h) <<< (w*(f (s+2^h)-f s))) =
        pulse w (f (s+2^h)) * sparse w m f h (s+2^h) := by
      rw [Nat.shiftLeft_eq, ← show pulse w (f (s+2^h)-f s) =
        2^(w*(f (s+2^h)-f s)) by simp [pulse,Nat.shiftLeft_eq]]
      rw [mul_comm (sparse _ _ _ _ _), ← mul_assoc, ← pulse_add,
        Nat.add_sub_of_le (hf (Nat.le_add_right s _))]
    rw [h1, ih]
    simp only [add_assoc]

theorem sparse_full (w m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (h : ℕ) (hh : m ≤ 2^h) :
    pulse w (f 0) * sparse w m f h 0 = ∑ k ∈ range m, pulse w (f k) := by
  rw [sparse_eq _ _ _ hf]
  simp only [zero_add]
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  omega

theorem treePowers_eq (m B g w i h : ℕ) (hh : B+1 ≤ 2^h) (hi : i < m) :
    treePowers m B g w i h = powers m B g w i (2*B+1) := by
  have hpos : Monotone (posOffset m g i) := by
    intro a b hab
    unfold posOffset
    gcongr
  have hneg : Monotone (negOffset m g i) := by
    intro a b hab
    unfold negOffset
    gcongr
  have he := sparse_full w (B+1) _ hpos h hh
  have he' := sparse_full w B _ hneg h (by omega)
  have hp : pulse w (posOffset m g i 0) = 1 := by simp [posOffset,pulse]
  rw [hp,one_mul] at he
  rw [treePowers, Nat.shiftLeft_eq, mul_comm (sparse w B _ _ _),
      ← show pulse w (negOffset m g i 0) = 2^(w*negOffset m g i 0) by simp [pulse,Nat.shiftLeft_eq],
      he,he',powers_eq,show 2*B+1 = B+(B+1) by omega,sum_range_add (fun k => pulse w (axisOffset m B i k ^ 2 / g)) B (B+1)]
  rw [add_comm (∑ k ∈ range B, pulse w (axisOffset m B i k ^ 2 / g))]
  congr 1
  · apply sum_congr rfl
    intro x hx
    unfold posOffset axisOffset offset
    by_cases hx' : x = 0
    · simp [hx']
    · rw [ite_eq_right (by omega),mul_add]
      have hx'' := Nat.mul_le_mul_left m (show 1 ≤ x by omega)
      rw [mul_one] at hx''
      congr 3
      omega
  · rw [← sum_range_reflect (fun l => pulse w (axisOffset m B i l ^ 2 / g)) B]
    apply sum_congr rfl
    intro x hx
    have hx' := mem_range.mp hx
    unfold negOffset axisOffset offset
    rw [ite_eq_right (by omega)]
    have h1 : m*(B-1-x) + m*(x+1) = m*B := by rw [← mul_add]; congr 1; omega
    congr 3
    omega

theorem treeCounts_eq (m B g w n i j h : ℕ) (hh : B+1 ≤ 2^h) (hi : i < m) (hj : j < m) :
    treeCounts m B g w n i j h = counts m B g w n i j := by
  simp only [treeCounts, counts, treePowers_eq _ _ _ _ _ _ hh hi,treePowers_eq _ _ _ _ _ _ hh hj]
  rfl

theorem treeRows_eq (m B g w low n K a d start length : ℕ) (hh : B+1 ≤ 512) (hl : start+length ≤ m) :
    treeRows m B g w low n K a d start length =
      centreRows m B g w low n K a d start length := by
  apply Bool.eq_iff_iff.mpr
  simp only [treeRows, centreRows, List.all_eq_true, List.mem_range]
  constructor
  · intro h r hr j hj
    have h' := h r hr j hj
    rw [treeCounts_eq _ _ _ _ _ _ _ 9 hh (by omega) (by omega)] at h'
    exact h'
  · intro h r hr j hj
    rw [treeCounts_eq _ _ _ _ _ _ _ 9 hh (by omega) (by omega)]
    exact h r hr j hj

theorem treeRows_join {m B g w low n K a d start len₁ len₂ : ℕ}
    (h₁ : treeRows m B g w low n K a d start len₁ = true)
    (h₂ : treeRows m B g w low n K a d (start+len₁) len₂ = true) :
    treeRows m B g w low n K a d start (len₁+len₂) = true := by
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
