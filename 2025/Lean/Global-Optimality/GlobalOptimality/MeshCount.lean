import GlobalOptimality.CapacityGeometry
import GlobalOptimality.SmallDiscs
import Mathlib.Data.Nat.Sqrt

/-! # Site counts for translated discs

A mesh square is represented by two lower coordinates measured in units of
1/m. Each lattice site is credited at the smallest distance to the square.
We count the eligible sites in a column using an integer square root.
All distance tests use strict integer thresholds.
-/

namespace GlobalOptimality.MeshCount
open Finset

/-- Reduction by reflection and an integer translation. -/
private noncomputable def coord (x : ℝ) (a : ℤ) : ℤ :=
  if x - ⌊x⌋ ≤ 1/2 then a - ⌊x⌋ else ⌊x⌋ + 1 - a

private theorem coord_injective (x : ℝ) : Function.Injective (coord x) := by
  intro a b h
  unfold coord at h
  split at h <;> omega

private noncomputable def reduced (x : ℝ) : ℝ :=
  min (x - ⌊x⌋) (⌊x⌋ + 1 - x)

private theorem reduced_bounds (x : ℝ) : 0 ≤ reduced x ∧ reduced x ≤ 1/2 := by
  unfold reduced
  have h := Int.floor_le x
  have h' := Int.lt_floor_add_one x
  constructor
  · exact le_min (by linarith) (by linarith)
  · by_cases h₀ : x - ⌊x⌋ ≤ 1/2
    · exact (min_le_left _ _).trans h₀
    · exact (min_le_right _ _).trans (by linarith)

private theorem coord_dist (x : ℝ) (a : ℤ) :
    |(coord x a : ℝ) - reduced x| = |(a : ℝ) - x| := by
  unfold coord reduced
  by_cases h : x - ⌊x⌋ ≤ 1/2
  · rw [ite_eq_left h, min_eq_left (by linarith)]
    push_cast
    congr 1
    ring
  · rw [ite_eq_right h, min_eq_right (by linarith)]
    push_cast
    rw [show (⌊x⌋ : ℝ) + 1 - a - ((⌊x⌋ : ℝ) + 1 - x) = -((a : ℝ) - x) by ring,
      abs_neg]

private theorem cell_exists (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∃ i < (m + 1) / 2, (i : ℝ) ≤ m * reduced x ∧ m * reduced x ≤ i + 1 := by
  let i := min ⌊m * reduced x⌋₊ ((m + 1) / 2 - 1)
  have hx := reduced_bounds x
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨i, by unfold i; omega, ?_, ?_⟩
  · have hi : i ≤ ⌊m * reduced x⌋₊ := min_le_left _ _
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg hm'.le hx.1))
  · unfold i
    rcases min_choice ⌊m * reduced x⌋₊ ((m + 1) / 2 - 1) with h | h
    · rw [h]
      exact (Nat.lt_floor_add_one _).le
    · rw [h]
      have hi : m ≤ 2 * ((m + 1) / 2 - 1) + 2 := by omega
      have hi' : (m : ℝ) ≤ 2 * (((m + 1) / 2 - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hm'.le]

/-- A column numbered k represents the integer abscissa k - B. -/
def offset (m B i k : ℕ) : ℕ := max (i + m * B - m * k) (m * k - (i + 1 + m * B))

private theorem offset_bound {m B i k : ℕ} {a : ℤ} {x : ℝ}
    (ha : (k : ℤ) = a + B) (hl : (i : ℝ) ≤ m * x) (hu : m * x ≤ i + 1) :
    (offset m B i k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * ((a : ℝ) - x) ^ 2 := by
  have ha' : (k : ℝ) = (a : ℝ) + B := by exact_mod_cast ha
  have h : (offset m B i k : ℝ) ≤ m * |(a : ℝ) - x| := by
    unfold offset
    push_cast
    apply max_le
    · by_cases hv : m * k ≤ i + m * B
      · rw [Nat.cast_sub hv]
        push_cast
        rw [ha']
        nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs ((a : ℝ) - x)) (Nat.cast_nonneg m)]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hv), Nat.cast_zero]
        positivity
    · by_cases hv : i + 1 + m * B ≤ m * k
      · rw [Nat.cast_sub hv]
        push_cast
        rw [ha']
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self ((a : ℝ) - x)) (Nat.cast_nonneg m)]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hv), Nat.cast_zero]
        positivity
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rwa [mul_pow, sq_abs] at hs

/-- The integer count of ordinates at squared distance strictly below q
from the closed centre interval [j/m, (j+1)/m]. -/
def rowCount (m j q : ℕ) : ℕ :=
  if q == 0 then 0 else
    let h := Nat.sqrt (q - 1)
    (j + 1 + h) / m + 1 + (h - j) / m

private theorem row_bound {m j q : ℕ} (hm : 0 < m)
    (s : Finset ℤ) (hs : ∀ y ∈ s, ((m : ℤ) * y - j - 1).toNat ^ 2 < q ∧
      ((j : ℤ) - m * y).toNat ^ 2 < q) : s.card ≤ rowCount m j q := by
  by_cases hq : q = 0
  · subst q
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (Nat.not_lt_zero _ (hs y hy).1)
    simp [he, rowCount]
  let h := Nat.sqrt (q - 1)
  let a := (j + 1 + h) / m
  let b := (h - j) / m
  have hb : s ⊆ Icc (-(b : ℤ)) (a : ℤ) := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hs y hy
    have h₁' : (m : ℤ) * y - j - 1 ≤ h :=
      Int.toNat_le.mp (Nat.le_sqrt'.mpr (Nat.le_sub_one_of_lt h₁))
    have h₂' : (j : ℤ) - m * y ≤ h :=
      Int.toNat_le.mp (Nat.le_sqrt'.mpr (Nat.le_sub_one_of_lt h₂))
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · have hn : (-y).toNat ≤ b := by
        apply (Nat.le_div_iff_mul_le hm).mpr
        by_cases ey : 0 ≤ y
        · simp [Int.toNat_of_nonpos (neg_nonpos.mpr ey)]
        · have hi : (-y).toNat * m + j ≤ h := by
            exact_mod_cast (show ((-y).toNat : ℤ) * m + j ≤ h by
              rw [Int.toNat_of_nonneg (by omega)]
              linarith)
          omega
      have : -y ≤ (b : ℤ) := Int.toNat_le.mp hn
      omega
    · apply Int.toNat_le.mp
      apply (Nat.le_div_iff_mul_le hm).mpr
      by_cases ey : y ≤ 0
      · simp [Int.toNat_of_nonpos ey]
      · exact_mod_cast (show (y.toNat : ℤ) * m ≤ (j : ℤ) + 1 + h by
          rw [Int.toNat_of_nonneg (by omega)]
          linarith)
  apply (card_le_card hb).trans
  rw [Int.card_Icc, rowCount, ite_eq_right (by simpa using hq)]
  change ((a : ℤ) + 1 - -(b : ℤ)).toNat ≤ a + 1 + b
  rw [show (a : ℤ) + 1 - -(b : ℤ) = ((a + 1 + b : ℕ) : ℤ) by push_cast; ring]
  simp

/-- The maximum possible count in a single column of the square. -/
def column (m B i j q k : ℕ) : ℕ :=
  rowCount m j (q - offset m B i k ^ 2)

/-- A recursive sum keeps the kernel computation on natural numbers. -/
def sumColumns (m B i j q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumColumns m B i j q n + column m B i j q n

theorem sumColumns_eq (m B i j q n : ℕ) :
    sumColumns m B i j q n = ∑ k ∈ range n, column m B i j q k := by
  induction n with
  | zero => simp [sumColumns]
  | succ n ih => rw [sumColumns, ih, sum_range_succ]

def squareCount (m B i j q : ℕ) : ℕ := sumColumns m B i j q (2 * B + 1)

private theorem column_bound {m B i j q k : ℕ} (hm : 0 < m)
    {x y : ℝ} (hix : (i : ℝ) ≤ m * x) (hix' : m * x ≤ i + 1)
    (hjy : (j : ℝ) ≤ m * y) (hjy' : m * y ≤ j + 1)
    (s : Finset ℤ) (hs : ∀ a ∈ s, (m : ℝ)^2 *
      ((((k : ℝ) - B) - x)^2 + ((a : ℝ) - y)^2) < q) :
    s.card ≤ column m B i j q k := by
  apply row_bound hm
  intro a ha
  have hx := offset_bound (a := (k : ℤ) - B) (k := k) (B := B) (by omega) hix hix'
  push_cast at hx
  have h := hs a ha
  have hy : (m : ℝ)^2 * ((a : ℝ) - y)^2 + (offset m B i k : ℝ)^2 < q := by
    linarith only [h, hx]
  have h₁ : ((((m : ℤ) * a - j - 1).toNat : ℝ)) ≤ m * |(a : ℝ) - y| := by
    by_cases hle : 0 ≤ (m : ℤ) * a - j - 1
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hle]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self ((a : ℝ) - y)) (Nat.cast_nonneg m)]
    · rw [Int.toNat_of_nonpos (le_of_not_ge hle), Nat.cast_zero]
      positivity
  have h₂ : ((((j : ℤ) - m * a).toNat : ℝ)) ≤ m * |(a : ℝ) - y| := by
    by_cases hle : 0 ≤ (j : ℤ) - m * a
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hle]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs ((a : ℝ) - y)) (Nat.cast_nonneg m)]
    · rw [Int.toNat_of_nonpos (le_of_not_ge hle), Nat.cast_zero]
      positivity
  have hsq (t : ℕ) (ht : (t : ℝ) ≤ m * |(a : ℝ) - y|) :
      t^2 < q - offset m B i k ^ 2 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
    rw [mul_pow, sq_abs] at hp
    have hc : t^2 + offset m B i k ^ 2 < q := by
      exact_mod_cast (show (t : ℝ)^2 + (offset m B i k : ℝ)^2 < q by linarith only [hp,hy])
    omega
  exact ⟨hsq _ h₁, hsq _ h₂⟩

/-- Upper bound on the site count for a disc whose centre has been reduced
to this mesh square. -/
theorem squareCount_bound {m B i j q : ℕ} (hm : 0 < m)
    {x y : ℝ} (hix : (i : ℝ) ≤ m * x) (hix' : m * x ≤ i + 1)
    (hjy : (j : ℝ) ≤ m * y) (hjy' : m * y ≤ j + 1)
    (s : Finset (ℤ × ℤ))
    (hs : ∀ p ∈ s, -(B : ℤ) ≤ p.1 ∧ p.1 ≤ B ∧
      (m : ℝ)^2 * (((p.1 : ℝ) - x)^2 + ((p.2 : ℝ) - y)^2) < q) :
    s.card ≤ squareCount m B i j q := by
  let slice (k : ℕ) := s.filter fun p => p.1 = (k : ℤ) - B
  have cover : s ⊆ (range (2*B+1)).biUnion slice := by
    intro p hp
    have hp' := hs p hp
    refine mem_biUnion.mpr ⟨(p.1 + B).toNat, mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨hp, by omega⟩
  have disj : ((range (2*B+1)) : Set ℕ).PairwiseDisjoint slice := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hp'
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hp').2
    omega
  apply (card_le_card cover).trans
  rw [card_biUnion disj, squareCount, sumColumns_eq]
  apply sum_le_sum
  intro k _
  let ys := (slice k).image Prod.snd
  have hy : ys.card = (slice k).card := by
    apply card_image_of_injOn
    intro p hp p' hp' he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) he
  rw [← hy]
  apply column_bound hm hix hix' hjy hjy'
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  have h := (hs p (mem_filter.mp hp).1).2.2
  rw [(mem_filter.mp hp).2] at h
  push_cast at h
  exact h

/-- Symmetry allows one triangular half of the mesh. -/
def check (m B q n : ℕ) : Bool :=
  (List.range ((m + 1) / 2)).all fun i =>
    (List.range (i + 1)).all fun j =>
      decide (squareCount m B i j q ≤ n)

private theorem coord_bound {x : ℝ} {a : ℤ} {B : ℕ} (h : |(a : ℝ) - x| ≤ B) :
    -(B : ℤ) ≤ coord x a ∧ coord x a ≤ B := by
  have h' := abs_le.mp ((coord_dist x a).trans_le h)
  have hx := reduced_bounds x
  have hlo : -(B : ℤ) ≤ coord x a := by
    exact_mod_cast (show -(B : ℝ) ≤ (coord x a : ℝ) by linarith)
  have hhi : coord x a < (B : ℤ) + 1 := by
    exact_mod_cast (show (coord x a : ℝ) < (B : ℝ) + 1 by linarith)
  exact ⟨hlo, by omega⟩

/-- A successful check bounds the number of sites at all real centres.
The threshold q encodes the strict upper limit m²r² < q. -/
theorem check_sound {m B q n : ℕ} (hm : 0 < m) (h : check m B q n = true)
    {c : ℂ} {r : ℝ} (hr : r ≤ B) (hq : (m : ℝ)^2 * r^2 < q) :
    (discSiteFinset c r).card ≤ n := by
  obtain ⟨i, hi, hix, hix'⟩ := cell_exists m hm c.re
  obtain ⟨j, hj, hjy, hjy'⟩ := cell_exists m hm c.im
  let f (p : ℤ × ℤ) := (coord c.re p.1, coord c.im p.2)
  have hf : Function.Injective f := fun _ _ he =>
    Prod.ext (coord_injective _ (congrArg Prod.fst he)) (coord_injective _ (congrArg Prod.snd he))
  let s := (discSiteFinset c r).image f
  have hs : ∀ p ∈ s, (-(B : ℤ) ≤ p.1 ∧ p.1 ≤ B) ∧ (-(B : ℤ) ≤ p.2 ∧ p.2 ≤ B) ∧
      (m : ℝ)^2 * (((p.1 : ℝ) - reduced c.re)^2 + ((p.2 : ℝ) - reduced c.im)^2) < q := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    have hd := mem_discSiteFinset.mp ha
    have hsq := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_sq_coordinates] at hsq
    change ((a.1 : ℝ) - c.re)^2 + ((a.2 : ℝ) - c.im)^2 ≤ r^2 at hsq
    have hr' := dist_nonneg.trans hd
    refine ⟨coord_bound ?_, coord_bound ?_, ?_⟩
    · apply le_trans _ hr
      by_contra! h
      nlinarith [sq_abs ((a.1 : ℝ) - c.re), sq_nonneg ((a.2 : ℝ) - c.im)]
    · apply le_trans _ hr
      by_contra! h
      nlinarith [sq_abs ((a.2 : ℝ) - c.im), sq_nonneg ((a.1 : ℝ) - c.re)]
    · dsimp [f]
      rw [← sq_abs ((coord c.re a.1 : ℝ) - _), ← sq_abs ((coord c.im a.2 : ℝ) - _),
        coord_dist, coord_dist, sq_abs, sq_abs]
      exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_lt hq
  have hcell (a b : ℕ) (ha : a < (m + 1)/2) (hb : b ≤ a) :
      squareCount m B a b q ≤ n :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha))
      b (List.mem_range.mpr (Nat.lt_succ_of_le hb)))
  change (discSiteFinset c r).card ≤ n
  rw [← card_image_of_injective _ hf]
  change s.card ≤ n
  rcases le_total j i with hji | hij
  · apply le_trans _ (hcell i j hi hji)
    apply squareCount_bound hm hix hix' hjy hjy'
    exact fun p hp => ⟨(hs p hp).1.1, (hs p hp).1.2, (hs p hp).2.2⟩
  · rw [← card_image_of_injective s Prod.swap_injective]
    apply le_trans _ (hcell j i hj hij)
    apply squareCount_bound hm hjy hjy' hix hix'
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨_, hb, hc⟩ := hs a ha
    exact ⟨hb.1, hb.2, by simpa [add_comm] using hc⟩


/-- Site caps for the small-radius bands in the preliminary reduction.
The first three thresholds follow from a mesh of side 1/8. -/
theorem card_le_4 {c : ℂ} {r : ℝ} (hr : r < 1) :
    (discSiteFinset c r).card ≤ 4 := by
  by_cases h : r < 0
  · have he : discSiteFinset c r = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ hp => (not_le_of_gt h) (dist_nonneg.trans (mem_discSiteFinset.mp hp))
    simp [he]
  apply check_sound (m := 8) (B := 1) (q := 64) (by decide) (by decide +kernel)
  · norm_num
    linarith
  · norm_num
    rw [abs_of_nonneg (le_of_not_gt h)]
    exact hr

theorem card_le_5 {c : ℂ} {r : ℝ} (hr : r^2 < 5/4) :
    (discSiteFinset c r).card ≤ 5 := by
  apply check_sound (m := 8) (B := 2) (q := 80) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

theorem card_le_6 {c : ℂ} {r : ℝ} (hr : r^2 < 25/16) :
    (discSiteFinset c r).card ≤ 6 := by
  apply check_sound (m := 8) (B := 2) (q := 100) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem card_le_7 {c : ℂ} {r : ℝ} (hr : r^2 < 32513/16384) :
    (discSiteFinset c r).card ≤ 7 := by
  apply check_sound (m := 128) (B := 2) (q := 32513) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem card_le_9 {c : ℂ} {r : ℝ} (hr : r^2 < 40833/16384) :
    (discSiteFinset c r).card ≤ 9 := by
  apply check_sound (m := 128) (B := 2) (q := 40833) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem card_le_12 {c : ℂ} {r : ℝ} (hr : r^2 < 13778/4096) :
    (discSiteFinset c r).card ≤ 12 := by
  apply check_sound (m := 64) (B := 2) (q := 13778) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith

theorem card_le_32 {c : ℂ} {r : ℝ} (hr : r^2 < 9.5) :
    (discSiteFinset c r).card ≤ 32 := by
  apply check_sound (m := 32) (B := 4) (q := 9728) (by decide) (by decide +kernel)
  · norm_num
    nlinarith
  · norm_num
    linarith


/-- A profile in units of 1/m². Each pair (q,n) bounds the count by n
strictly below q. The final row is checked above the largest radius so
that a closed upper endpoint is included. -/
def profileCheck (m B : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun p => check m B p.1 p.2

def threshold (rows : List (ℕ × ℕ)) (q : ℕ) : ℕ :=
  match rows with
  | [] => 0
  | p :: ps => if q < p.1 then p.2 else threshold ps q

theorem threshold_sound {m B : ℕ} (hm : 0 < m) {rows : List (ℕ × ℕ)}
    (hc : profileCheck m B rows = true)
    {c : ℂ} {r : ℝ} (hr : r ≤ B)
    (hh : ∃ p ∈ rows, (m : ℝ)^2 * r^2 < p.1) :
    (discSiteFinset c r).card ≤ threshold rows ⌊(m : ℝ)^2 * r^2⌋₊ := by
  induction rows with
  | nil => simp at hh
  | cons p ps ih =>
    simp only [profileCheck, List.all_cons, Bool.and_eq_true] at hc
    rw [threshold]
    split
    · have hlt : (m : ℝ)^2 * r^2 < p.1 := by
        have h := Nat.lt_floor_add_one ((m : ℝ)^2 * r^2)
        exact h.trans_le (by exact_mod_cast (show ⌊(m : ℝ)^2 * r^2⌋₊ + 1 ≤ p.1 by omega))
      exact check_sound hm hc.1 hr hlt
    · apply ih hc.2
      obtain ⟨p', hp', hq⟩ := hh
      rcases List.mem_cons.mp hp' with he | he
      · subst p'
        have := (Nat.floor_lt (by positivity : 0 ≤ (m : ℝ)^2 * r^2)).mpr hq
        exact False.elim (by omega)
      · exact ⟨p', he, hq⟩

/-- A coarse profile for the whole radius range up to 14, in units of 1/64.
Rows with the same threshold are combined. -/
def profile14 : List (ℕ × ℕ) := [
  (16, 1), (25, 2), (32, 3), (64, 4), (80, 5), (100, 6), (113, 7),
  (128, 8), (153, 9), (160, 10), (200, 12), (225, 13), (260, 14), (272, 15),
  (289, 16), (305, 17), (320, 19), (392, 21), (410, 22), (416, 23), (442, 24),
  (461, 25), (468, 26), (493, 27), (521, 28), (544, 30), (593, 32), (625, 33),
  (640, 35), (698, 37), (706, 38), (740, 39), (745, 40), (793, 41), (800, 42),
  (832, 44), (850, 45), (857, 46), (873, 47), (898, 48), (905, 49), (928, 50),
  (1009, 52), (1010, 53), (1040, 54), (1082, 56), (1088, 57), (1105, 58), (1152, 60),
  (1156, 61), (1157, 62), (1189, 63), (1217, 64), (1249, 65), (1280, 67), (1346, 69),
  (1360, 70), (1361, 71), (1385, 72), (1405, 73), (1433, 74), (1440, 75), (1458, 76),
  (1492, 77), (1513, 78), (1538, 79), (1570, 81), (1597, 82), (1600, 83), (1649, 85),
  (1664, 87), (1717, 89), (1730, 90), (1745, 91), (1762, 92), (1800, 93), (1825, 94),
  (1853, 95), (1856, 96), (1913, 97), (1921, 98), (1936, 99), (1961, 100), (1985, 101),
  (2000, 102), (2025, 104), (2057, 106), (2080, 108), (2164, 112), (2169, 113), (2173, 114),
  (2210, 115), (2285, 116), (2297, 117), (2329, 118), (2330, 119), (2353, 120), (2378, 121),
  (2384, 122), (2404, 123), (2425, 124), (2448, 125), (2465, 126), (2498, 127), (2500, 128),
  (2545, 130), (2560, 131), (2561, 133), (2624, 135), (2692, 137), (2693, 138), (2705, 139),
  (2722, 140), (2745, 142), (2825, 144), (2848, 146), (2920, 148), (2938, 150), (2941, 151),
  (2978, 152), (3037, 154), (3060, 155), (3076, 156), (3104, 157), (3125, 158), (3145, 159),
  (3161, 160), (3200, 162), (3221, 163), (3233, 164), (3250, 165), (3265, 167), (3281, 169),
  (3328, 171), (3361, 173), (3392, 175), (3492, 177), (3505, 178), (3509, 179), (3541, 180),
  (3560, 181), (3625, 183), (3649, 184), (3664, 185), (3665, 186), (3690, 187), (3697, 188),
  (3700, 189), (3754, 190), (3769, 191), (3796, 192), (3805, 193), (3821, 194), (3860, 195),
  (3865, 196), (3874, 197), (3890, 198), (3897, 199), (3929, 200), (3961, 202), (4000, 204),
  (4121, 208), (4148, 209), (4157, 210), (4160, 211), (4194, 213), (4225, 215), (4292, 217),
  (4321, 218), (4338, 219), (4352, 220), (4360, 221), (4405, 222), (4409, 223), (4410, 224),
  (4420, 225), (4481, 227), (4516, 228), (4517, 229), (4573, 230), (4610, 232), (4625, 233),
  (4640, 235), (4657, 236), (4672, 237), (4736, 239), (4768, 241), (4777, 242), (4813, 244),
  (4825, 245), (4850, 246), (4889, 248), (4896, 250), (4985, 252), (5024, 254), (5069, 256),
  (5108, 257), (5114, 258), (5140, 259), (5162, 260), (5185, 261), (5200, 262), (5265, 265),
  (5297, 266), (5321, 267), (5328, 268), (5345, 269), (5380, 271), (5384, 272), (5410, 273),
  (5440, 275), (5476, 277), (5490, 278), (5525, 279), (5553, 281), (5554, 282), (5585, 283),
  (5617, 284), (5696, 287), (5713, 289), (5760, 291), (5840, 293), (5850, 294), (5881, 295),
  (5904, 296), (5905, 297), (5913, 298), (5920, 299), (5968, 300), (5986, 301), (6010, 302),
  (6025, 303), (6032, 304), (6068, 305), (6073, 306), (6100, 307), (6152, 309), (6170, 310),
  (6173, 311), (6201, 312), (6250, 314), (6253, 315), (6292, 316), (6301, 317), (6322, 318),
  (6329, 319), (6381, 320), (6425, 322), (6464, 324), (6466, 325), (6497, 327), (6560, 329),
  (6613, 332), (6625, 333), (6628, 334), (6656, 335), (6705, 337), (6760, 339), (6773, 341),
  (6817, 343), (6884, 345), (6885, 346), (6925, 347), (6953, 348), (6970, 349), (6980, 350),
  (6997, 351), (7034, 352), (7066, 353), (7076, 354), (7082, 356), (7129, 357), (7145, 358),
  (7146, 359), (7184, 360), (7200, 361), (7225, 364), (7250, 366), (7289, 368), (7328, 370),
  (7389, 372), (7412, 373), (7433, 374), (7453, 375), (7465, 376), (7474, 377), (7508, 378),
  (7540, 379), (7565, 380), (7570, 381), (7625, 382), (7673, 384), (7712, 386), (7760, 388),
  (7785, 390), (7801, 391), (7817, 392), (7844, 393), (7850, 394), (7888, 395), (7897, 396),
  (7913, 397), (7930, 398), (7969, 399), (7985, 400), (8000, 401), (8036, 402), (8053, 403),
  (8066, 404), (8098, 406), (8145, 408), (8177, 410), (8192, 412), (8209, 413), (8245, 415),
  (8273, 416), (8296, 417), (8320, 418), (8420, 421), (8433, 422), (8450, 423), (8465, 424),
  (8469, 425), (8480, 426), (8578, 428), (8585, 429), (8608, 430), (8642, 432), (8660, 434),
  (8665, 435), (8722, 436), (8738, 437), (8749, 438), (8776, 439), (8818, 441), (8840, 443),
  (8905, 445), (8929, 446), (8948, 447), (8957, 448), (8980, 449), (8989, 450), (9025, 451),
  (9041, 452), (9076, 453), (9081, 454), (9113, 455), (9140, 457), (9161, 458), (9220, 459),
  (9225, 460), (9241, 461), (9248, 462), (9257, 464), (9280, 466), (9281, 467), (9344, 469),
  (9377, 471), (9425, 473), (9441, 475), (9472, 477), (9536, 479), (9554, 481), (9601, 483),
  (9685, 485), (9697, 486), (9700, 487), (9792, 489), (9810, 491), (9860, 492), (9866, 493),
  (9892, 494), (9898, 495), (9928, 496), (10000, 498), (10025, 500), (10026, 501), (10049, 502),
  (10057, 503), (10064, 504), (10081, 506), (10138, 507), (10145, 508), (10161, 509), (10193, 510),
  (10196, 511), (10265, 512), (10301, 514), (10333, 516), (10345, 517), (10370, 518), (10400, 520),
  (10489, 526), (10530, 528), (10537, 530), (10585, 532), (10656, 534), (10729, 536), (10784, 538),
  (10829, 540), (10841, 541), (10865, 542), (10880, 545), (11009, 549), (11024, 550), (11025, 552),
  (11050, 553), (11065, 554), (11125, 555), (11140, 556), (11141, 557), (11216, 559), (11225, 560),
  (11236, 561), (11240, 562), (11257, 563), (11285, 564), (11290, 566), (11300, 567), (11321, 568),
  (11425, 569), (11441, 571), (11492, 573), (11509, 574), (11525, 575), (11570, 577), (11584, 579),
  (11633, 581), (11665, 583), (11713, 585), (11777, 587), (11808, 589), (11810, 590), (11840, 592),
  (11849, 593), (11881, 596), (11936, 598), (11945, 600), (12025, 602), (12064, 604), (12178, 608),
  (12226, 610), (12290, 612), (12301, 613), (12308, 614), (12337, 615), (12340, 616), (12349, 617),
  (12385, 618), (12401, 619), (12410, 620), (12436, 621), (12461, 622), (12500, 623), (12506, 624),
  (12538, 625), (12545, 626)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem profile14_checked : profileCheck 8 14 profile14 = true := by decide +kernel

theorem card_le_profile14 {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 14) :
    (discSiteFinset c r).card ≤ threshold profile14 ⌊64 * r^2⌋₊ := by
  have hr' : r ≤ (14 : ℕ) := by exact_mod_cast h
  have hh : ∃ p ∈ profile14, (8 : ℝ)^2 * r^2 < p.1 := by
    refine ⟨(12545, 626), by decide +kernel, ?_⟩
    norm_num
    nlinarith
  have hs := threshold_sound (c := c) (by decide) profile14_checked hr' hh
  norm_num at hs
  exact hs

end GlobalOptimality.MeshCount
