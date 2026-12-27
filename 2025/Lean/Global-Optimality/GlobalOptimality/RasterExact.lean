import GlobalOptimality.RasterCount

/-! # Lower bounds from the same footprint profile

For each lattice column construct the complete integer interval counted
by the two jumps. This direction is used when an edge transfer depends
on the exact cardinalities of its two grants.
-/
namespace GlobalOptimality.MeshWords.Raster
open Finset
noncomputable section
set_option maxHeartbeats 600000

theorem sufficient {a z : ℤ} {m h : ℕ} (hl : a-h ≤ m*z) (hu : (m:ℤ)*z ≤ a+1+h) :
    gap m a z ≤ h := by
  unfold gap
  omega

theorem full_ordinates (r : Raster) {j h : ℕ} (hj : j < r.m)
    (s : Finset ℤ) (hs : ∀ p, gap r.m j p ≤ h → p ∈ s) :
    r.size j h ≤ s.card := by
  let A := h/r.m
  let B := h%r.m
  have hm : 0 < (r.m:ℤ) := by omega
  have hb : B < r.m := Nat.mod_lt _ (by omega)
  have he : (r.m:ℤ)*A + B = h := by exact_mod_cast Nat.div_add_mod h r.m
  let lo := if j < B+1 then -(A:ℤ) else 1-(A:ℤ)
  let hi := if r.m-1-B ≤ j then (A:ℤ)+1 else (A:ℤ)
  have hsub : Icc lo hi ⊆ s := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp hp
    apply hs
    apply sufficient
    · have h₁ := mul_le_mul_of_nonneg_left hl hm.le
      unfold lo at h₁
      split at h₁ <;> simp only [mul_sub,mul_one,mul_neg] at h₁ <;> omega
    · have h₁ := mul_le_mul_of_nonneg_left hu hm.le
      unfold hi at h₁
      split at h₁ <;> (try rw [mul_add,mul_one] at h₁) <;> omega
  apply le_trans _ (card_le_card hsub)
  rw [Int.card_Icc]
  simp only [lo,hi,size,A,B]
  split_ifs <;> omega

theorem full_column (r : Raster) (i k : ℕ) {j : ℕ} (hj : j < r.m) (s : Finset ℤ)
    (hs : ∀ p, r.has (i,j) (k-r.b,p) → p ∈ s) : r.amount i k j ≤ s.card := by
  unfold amount
  split
  · apply full_ordinates r hj s
    intro p hp
    apply hs
    simp only [has,eq_dx,sq]
    have he := (Nat.mul_le_mul hp hp).trans (Nat.sqrt_le _)
    omega
  exact Nat.zero_le _

theorem full_count (r : Raster) {i j : ℕ} (hj : j < r.m)
    (s : Finset (ℤ × ℤ)) (hs : ∀ p, r.has (i,j) p → p ∈ s) :
    r.value i j ≤ s.card := by
  let slice (k : ℕ) := s.filter fun p => p.1 = (k:ℤ)-r.b
  have cover : (range (2*r.b+1)).biUnion slice ⊆ s := by
    intro p hp
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hk).1
  have disj : ((range (2*r.b+1)) : Set ℕ).PairwiseDisjoint slice := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hp'
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hp').2
    omega
  apply le_trans _ (card_le_card cover)
  rw [card_biUnion disj]
  apply sum_le_sum
  intro k _
  let ys := (slice k).image Prod.snd
  apply le_trans _ (card_image_le (s := slice k) (f := Prod.snd))
  apply full_column r _ _ hj
  intro a ha
  exact mem_image.mpr ⟨((k:ℤ)-r.b,a),mem_filter.mpr ⟨hs _ ha,rfl⟩,rfl⟩

theorem full_periodic {r : Raster} (hr : r.Valid) (x y : ℕ)
    (s : Finset (ℤ × ℤ)) (hs : ∀ p, r.has (x,y) p → p ∈ s) :
    r.value (x%r.m) (y%r.m) ≤ s.card := by
  let t : ℤ × ℤ := (↑(x/r.m),↑(y/r.m))
  have he : (↑(x%r.m) + (r.m:ℤ)*t.1,↑(y%r.m) + (r.m:ℤ)*t.2) = ((x:ℤ),(y:ℤ)) := by
    exact Prod.ext (by dsimp [t]; exact_mod_cast Nat.mod_add_div x r.m)
      (by dsimp [t]; exact_mod_cast Nat.mod_add_div y r.m)
  apply le_trans _ (card_image_le (s := s) (f := fun p => p-t))
  apply full_count r (Nat.mod_lt _ hr.pos)
  intro a ha
  refine mem_image.mpr ⟨a+t,hs _ ?_,add_sub_cancel_right _ _⟩
  rwa [← has_shift r _ _ t,he] at ha

def lower (r : Raster) (l u v w n : ℕ) : Bool :=
  let mask := MeshWords.mask r.m l u v w
  decide (n ≤ 2048) && ((r.table + fill r.m (2048-n)) &&& mask == mask)

theorem lower_sound {r : Raster} (hr : r.Valid) {l u v w n x y : ℕ}
    (hl : l ≤ x) (hu : x ≤ u) (hv : v ≤ y) (hw : y ≤ w)
    (ht : r.lower l u v w n = true) :
    n ≤ r.value (x%r.m) (y%r.m) := by
  simp only [lower,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  by_contra! hn
  have h := ht.2
  have h₀ : 0 < n := by omega
  rw [table_eq hr,mask_eq hr.pos,fill_eq hr.pos,← plus_matrix] at h
  have hx := Nat.mod_lt x hr.pos
  have hy := Nat.mod_lt y hr.pos
  have hb := congrArg (fun p : ℕ => p.testBit (12*r.m*(x%r.m)+(12*(y%r.m)+11))) h
  have ha' : ∀ i < r.m, ∀ j < r.m, r.value i j + (2048-n) < 4096 := by
    intro i _ j _
    have := value_le hr i j
    omega
  have hs : ∀ i < r.m, ∀ j < r.m, stencil r.m l u v w i j < 4096 := by
    intros
    unfold stencil
    split <;> decide
  rw [Nat.testBit_and,bit_matrix ha' hx hy,bit_matrix hs hx hy,stencil,
    ite_eq_left ⟨covers_mod hr.pos hl hu,covers_mod hr.pos hv hw⟩] at hb
  have hp : r.value (x%r.m) (y%r.m)+(2048-n) < 2048 := by omega
  rw [Nat.testBit_lt_two_pow (i := 11) hp] at hb
  exact absurd hb (by decide)

end
end GlobalOptimality.MeshWords.Raster
