import GlobalOptimality.CapacityGeometry

/-! # A finite lattice count for radius ten

Reduce each coordinate by a translation and, if necessary, a reflection.
In units of 1/16 the centre lies in one of eight closed intervals. A
check of the 64 pairs of intervals gives a uniform upper bound.
-/

namespace GlobalOptimality
open Finset

private def offset (i : ℕ) (a : ℤ) : ℤ :=
  max 0 (max (16*a - (i:ℤ) - 1) ((i:ℤ) - 16*a))

private noncomputable def coordinate (x : ℝ) (z : ℤ) : ℤ :=
  if x - ⌊x⌋ ≤ 1/2 then z - ⌊x⌋ else ⌊x⌋ + 1 - z

private noncomputable def cell (x : ℝ) : ℕ :=
  ⌊16 * min (x - ⌊x⌋) (⌊x⌋ + 1 - x)⌋₊ ⊓ 7

private theorem coordinate_injective (x : ℝ) : Function.Injective (coordinate x) := by
  intro a b h
  unfold coordinate at h
  split at h <;> omega

private theorem coordinate_bound (x : ℝ) (z : ℤ) (h : |(z:ℝ) - x| ≤ 10) :
    coordinate x z ∈ Icc (-10) 10 ∧
    ((offset (cell x) (coordinate x z) : ℝ))^2 ≤ 256 * ((z:ℝ) - x)^2 := by
  let u := min (x - ⌊x⌋) (⌊x⌋ + 1 - x)
  let a := coordinate x z
  have hx : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le _)
  have hx' : 0 ≤ (⌊x⌋ : ℝ) + 1 - x := sub_nonneg.mpr (Int.lt_floor_add_one _).le
  have hu : 0 ≤ u := le_min hx hx'
  have hu' : u ≤ 1/2 := by
    by_cases h' : x - ⌊x⌋ ≤ 1/2
    · exact (min_le_left _ _).trans h'
    · exact (min_le_right _ _).trans (by linarith)
  have he : abs ((a:ℝ) - u) = abs ((z:ℝ) - x) := by
    unfold a coordinate u
    by_cases ht : x - ⌊x⌋ ≤ 1/2
    · rw [ite_eq_left ht, min_eq_left (by linarith)]
      push_cast
      congr 1
      ring
    · rw [ite_eq_right ht, min_eq_right (by linarith)]
      push_cast
      rw [show (⌊x⌋:ℝ) + 1 - z - ((⌊x⌋:ℝ) + 1 - x) = -((z:ℝ)-x) by ring, abs_neg]
  have ha := abs_le.mp (he.trans_le h)
  constructor
  · apply mem_Icc.mpr
    have h₁ : (-10:ℝ) ≤ a := by linarith
    have h₂ : (a:ℝ) < 11 := by linarith
    have h₁' : -10 ≤ a := by exact_mod_cast h₁
    have h₂' : a < 11 := by exact_mod_cast h₂
    change -10 ≤ a ∧ a ≤ 10
    omega
  let i := cell x
  have hi : i ≤ 7 := min_le_right _ _
  have h₁ : (i:ℝ) ≤ 16*u :=
    le_trans (by exact_mod_cast (min_le_left ⌊16*u⌋₊ 7)) (Nat.floor_le (by positivity))
  have h₂ : 16*u ≤ (i:ℝ)+1 := by
    change 16*u ≤ ((min ⌊16*u⌋₊ 7 : ℕ):ℝ)+1
    rcases min_choice ⌊16*u⌋₊ 7 with h' | h'
    · rw [h']
      exact (Nat.lt_floor_add_one _).le
    · rw [h']
      norm_num
      linarith
  have hb : (offset i a : ℝ) ≤ 16 * |(a:ℝ) - u| := by
    unfold offset
    push_cast
    apply max_le
    · positivity
    · apply max_le <;> linarith [le_abs_self ((a:ℝ)-u), neg_le_abs ((a:ℝ)-u)]
  have hs := pow_le_pow_left₀ (by unfold offset; positivity : 0 ≤ (offset i a : ℝ)) hb 2
  rw [he, mul_pow, sq_abs] at hs
  norm_num at hs
  exact hs

private def meshSites (i j : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-10) 10) ×ˢ (Icc (-10) 10)).filter fun p =>
    offset i p.1 ^ 2 + offset j p.2 ^ 2 ≤ 25600

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem mesh_checked (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) :
    (meshSites i j).card ≤ 321 := by
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem card_le_321 {c : ℂ} {r : ℝ} (hr : r ≤ 10) :
    (discSiteFinset c r).card ≤ 321 := by
  let f := fun p : ℤ × ℤ => (coordinate c.re p.1, coordinate c.im p.2)
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (coordinate_injective _ (congrArg Prod.fst h))
      (coordinate_injective _ (congrArg Prod.snd h))
  have hs : (discSiteFinset c r).image f ⊆ meshSites (cell c.re) (cell c.im) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hd := pow_le_pow_left₀ dist_nonneg ((mem_discSiteFinset.mp hp).trans hr) 2
    rw [dist_sq_coordinates] at hd
    change ((p.1:ℝ)-c.re)^2+((p.2:ℝ)-c.im)^2 ≤ 10^2 at hd
    have hx := coordinate_bound c.re p.1 (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((p.2:ℝ)-c.im)])
    have hy := coordinate_bound c.im p.2 (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((p.1:ℝ)-c.re)])
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx.1,hy.1⟩, ?_⟩
    dsimp [f]
    exact_mod_cast (show (offset (cell c.re) (coordinate c.re p.1) : ℝ)^2 +
      (offset (cell c.im) (coordinate c.im p.2) : ℝ)^2 ≤ 25600 by
        linarith [hx.2, hy.2])
  rw [← card_image_of_injective _ hf]
  exact (card_le_card hs).trans (mesh_checked _ _ (min_le_right _ _) (min_le_right _ _))

end GlobalOptimality
