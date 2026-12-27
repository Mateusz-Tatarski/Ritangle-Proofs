import GlobalOptimality.MeshRaster
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Card

/-! # Counting lattice columns in a closed mesh square -/
namespace GlobalOptimality.MeshWords.Raster
open Finset
noncomputable section
set_option maxHeartbeats 700000

def gap (m : ℕ) (a z : ℤ) : ℕ := max (a-m*z).toNat (m*z-a-1).toNat

def has (r : Raster) (a p : ℤ × ℤ) : Prop :=
  gap r.m a.1 p.1 ^ 2 + gap r.m a.2 p.2 ^ 2 ≤ r.q

theorem gap_shift (m : ℕ) (a z t : ℤ) : gap m (a+m*t) (z+t) = gap m a z := by
  unfold gap
  rw [mul_add]
  congr 1 <;> omega

theorem gap_flip (m : ℕ) (a z : ℤ) : gap m (-a-1) (-z) = gap m a z := by
  unfold gap
  rw [mul_neg]
  omega

theorem has_shift (r : Raster) (a p t : ℤ × ℤ) :
    r.has (a.1+r.m*t.1,a.2+r.m*t.2) (p+t) ↔ r.has a p := by
  simp only [has,Prod.fst_add,Prod.snd_add,gap_shift]

theorem allowed {a z : ℤ} {m h : ℕ} (hg : gap m a z ≤ h) :
    a-h ≤ m*z ∧ (m:ℤ)*z ≤ a+1+h := by
  unfold gap at hg
  omega

variable {r : Raster}

theorem eq_dx (r : Raster) (i k : ℕ) :
    gap r.m i (k-r.b : ℤ) = r.dx i k := by
  unfold gap dx
  rw [mul_sub,← Int.natCast_mul,← Int.natCast_mul]
  omega

theorem ordinates (r : Raster) {j h : ℕ} (hj : j < r.m)
    (s : Finset ℤ) (hs : ∀ p ∈ s, gap r.m j p ≤ h) :
    s.card ≤ r.size j h := by
  let A := h/r.m
  let B := h%r.m
  have hm : 0 < (r.m:ℤ) := by omega
  have hb : B < r.m := Nat.mod_lt _ (by omega)
  have he : (r.m:ℤ)*A + B = h := by exact_mod_cast Nat.div_add_mod h r.m
  let lo := if j < B+1 then -(A:ℤ) else 1-(A:ℤ)
  let hi := if r.m-1-B ≤ j then (A:ℤ)+1 else (A:ℤ)
  have hsub : s ⊆ Icc lo hi := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := allowed (hs p hp)
    rw [mem_Icc]
    constructor
    · by_contra! hn
      have h' : p+1 ≤ lo := by omega
      have h'' := mul_le_mul_of_nonneg_left h' hm.le
      unfold lo at h''
      split at h'' <;> simp only [mul_add,mul_one,mul_sub,mul_neg] at h'' <;> omega
    · by_contra! hn
      have h' : hi+1 ≤ p := by omega
      have h'' := mul_le_mul_of_nonneg_left h' hm.le
      unfold hi at h''
      split at h'' <;> simp only [mul_add,mul_one] at h'' <;> omega
  apply (card_le_card hsub).trans
  rw [Int.card_Icc]
  simp only [lo,hi,size,A,B]
  split_ifs <;> omega

theorem column (r : Raster) (i k : ℕ) {j : ℕ} (hj : j < r.m) (s : Finset ℤ)
    (hs : ∀ p ∈ s, r.has (i,j) (k-r.b,p)) : s.card ≤ r.amount i k j := by
  simp only [has,eq_dx,sq] at hs
  unfold amount
  split
  · apply ordinates r hj s
    intro p hp
    apply Nat.le_sqrt'.mpr
    rw [sq]
    have := hs p hp
    omega
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      have := hs p hp
      omega)
    simp [he]

theorem count (hr : r.Valid) {i j : ℕ} (hi : i < r.m) (hj : j < r.m)
    (s : Finset (ℤ × ℤ)) (hs : ∀ p ∈ s, r.has (i,j) p) :
    s.card ≤ r.value i j := by
  let slice (k : ℕ) := s.filter fun p => p.1 = (k:ℤ)-r.b
  have cover : s ⊆ (range (2*r.b+1)).biUnion slice := by
    intro p hp
    have ht : gap r.m i p.1 < r.m*r.b := by
      have hl : gap r.m i p.1 * gap r.m i p.1 < r.m*r.b*(r.m*r.b) :=
        lt_of_le_of_lt (by simpa [has,sq] using (Nat.le_add_right _ _).trans (hs p hp)) hr.rad
      exact lt_of_not_ge (fun h => hl.not_ge (Nat.mul_le_mul h h))
    have hm : 0 < (r.m:ℤ) := by exact_mod_cast hr.pos
    have h₂ : -(r.b:ℤ) ≤ p.1 ∧ p.1 ≤ r.b := by
      have hw : (gap r.m i p.1:ℤ) < (r.m:ℤ)*r.b := by exact_mod_cast ht
      have hh := allowed (h := gap r.m i p.1) (a := i) (m := r.m) (z := p.1) le_rfl
      constructor
      · apply le_of_mul_le_mul_left _ hm
        rw [mul_neg]
        omega
      · by_contra! hn
        have he := mul_le_mul_of_nonneg_left (show (r.b:ℤ)+1 ≤ p.1 by omega) hm.le
        rw [mul_add,mul_one] at he
        omega
    refine mem_biUnion.mpr ⟨(p.1 + r.b).toNat, mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨hp, by omega⟩
  apply (card_le_card cover).trans
  apply (card_biUnion_le).trans
  apply sum_le_sum
  intro k _
  let ys := (slice k).image Prod.snd
  have hy : ys.card = (slice k).card := by
    apply card_image_of_injOn
    intro p hp p' hp' he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) he
  rw [← hy]
  apply column r _ _ hj
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  have h := hs p (mem_filter.mp hp).1
  rwa [← (mem_filter.mp hp).2,Prod.mk.eta]

theorem periodic (hr : r.Valid) (x y : ℕ)
    (s : Finset (ℤ × ℤ)) (hs : ∀ p ∈ s, r.has (x,y) p) :
    s.card ≤ r.value (x%r.m) (y%r.m) := by
  let t : ℤ × ℤ := (↑(x/r.m),↑(y/r.m))
  have he : (↑(x%r.m) + (r.m:ℤ)*t.1,↑(y%r.m) + (r.m:ℤ)*t.2) = ((x:ℤ),(y:ℤ)) := by
    exact Prod.ext (by dsimp [t]; exact_mod_cast Nat.mod_add_div x r.m)
      (by dsimp [t]; exact_mod_cast Nat.mod_add_div y r.m)
  rw [← card_image_of_injective s (show Function.Injective (fun p => p-t) from fun _ _ h => sub_left_inj.mp h)]
  apply count hr (Nat.mod_lt _ hr.pos) (Nat.mod_lt _ hr.pos)
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  rw [← has_shift r _ _ t, he,sub_add_cancel]
  exact hs p hp

end
end GlobalOptimality.MeshWords.Raster
