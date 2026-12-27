module

public import Achievability.Construction
public import Achievability.Asymptotics

/-! # Family
The integral period lattice, finite representative boxes, and the covering family.
-/

open Filter
open scoped Topology

@[expose] public section

namespace Achievability

noncomputable section

def scale (m : ℕ) : ℤ := (m : ℤ) + 1

def rows (m : ℕ) : ℤ := ⌈Real.sqrt 3 * ((m : ℝ) + 1)⌉

def coarseRadius (m : ℕ) : ℤ := 30 * scale m

def coarseHeight (m : ℕ) : ℤ := 30 * rows m

theorem cast_coarseRadius (m : ℕ) : (coarseRadius m : ℝ) = radius m := by
  simp [coarseRadius, scale, radius]

theorem cast_coarseHeight (m : ℕ) : (coarseHeight m : ℝ) = height m := by
  simp [coarseHeight, height, rows]

theorem coarseRadius_ge (m : ℕ) : 30 ≤ coarseRadius m := by
  unfold coarseRadius scale
  omega

theorem coarseHeight_pos (m : ℕ) : 0 < coarseHeight m := by
  have h : 0 < Real.sqrt 3 * radius m := mul_pos (by positivity) (radius_pos m)
  have h' := h.trans_le (height_ge m)
  rw [← cast_coarseHeight] at h'
  exact_mod_cast h'

theorem coarseHeight_sq (m : ℕ) : 3 * coarseRadius m ^ 2 ≤ coarseHeight m ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have ha := height_ge m
  have hb : 0 ≤ height m + Real.sqrt 3 * radius m := by
    have h := mul_nonneg (Real.sqrt_nonneg 3) (radius_pos m).le
    linarith
  have hh := mul_nonneg (sub_nonneg.mpr ha) hb
  have he : (Real.sqrt 3 * radius m)^2 = 3 * radius m ^ 2 := by
    rw [mul_pow, hs]
  have h' : 3 * radius m ^ 2 ≤ height m ^ 2 := by nlinarith
  rw [← cast_coarseRadius, ← cast_coarseHeight] at h'
  exact_mod_cast h'

/-- Grid indices in the half-open rectangular representative domain. The
rectangle is used with a horizontal shift when crossing a vertical period. -/
def gridBox (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (2 * coarseRadius m)) ×ˢ (Finset.Ico 0 (coarseHeight m))

/-- The same representative domain in microscopic basis coordinates. -/
def microBox (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (10 * scale m)) ×ˢ (Finset.Ico 0 (6 * rows m))

def repairOrbits (m : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (gridBox m).filter (fun z => needsRepair (coarseRadius m) (coarseHeight m) z.1 z.2)

def fineOrbits (m : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (microBox m).filter (fun z => retained (coarseRadius m) (coarseHeight m) z.1 z.2)

theorem gridBox_area (m : ℕ) : ((gridBox m).card : ℝ) = area m := by
  have hr := coarseRadius_ge m
  have hh := coarseHeight_pos m
  rw [gridBox, Finset.card_product, Int.card_Ico, Int.card_Ico, sub_zero, sub_zero]
  push_cast
  have h1 : (((2 * coarseRadius m).toNat : ℕ) : ℝ) = ((2 * coarseRadius m : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * coarseRadius m by omega)
  have h2 : ((coarseHeight m).toNat : ℝ) = (coarseHeight m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hh.le
  rw [h1, h2]
  push_cast
  simp [area, cast_coarseHeight, cast_coarseRadius]

/-- Reduction of an integer pair under periods (W,0) and (S,H). -/
theorem representative_exists (W H S x y : ℤ) (hW : 0 < W) (hH : 0 < H) :
    ∃ x' y' i j : ℤ, 0 ≤ x' ∧ x' < W ∧ 0 ≤ y' ∧ y' < H ∧
      x = x' + W * i + S * j ∧ y = y' + H*j := by
  let j := y / H
  let z := x - S*j
  refine ⟨z % W, y % H, z/W, j, Int.emod_nonneg _ hW.ne', Int.emod_lt_of_pos _ hW,
    Int.emod_nonneg _ hH.ne', Int.emod_lt_of_pos _ hH, ?_, ?_⟩
  · have h := Int.emod_add_mul_ediv z W
    dsimp [z] at h ⊢
    linarith
  · exact (Int.emod_add_mul_ediv y H).symm

theorem representative_unique (W H S x y x' y' i j : ℤ)
    (hx : 0 ≤ x ∧ x < W) (hx' : 0 ≤ x' ∧ x' < W)
    (hy : 0 ≤ y ∧ y < H) (hy' : 0 ≤ y' ∧ y' < H)
    (ex : x = x' + W * i + S * j) (ey : y = y' + H * j) :
    x = x' ∧ y = y' := by
  have hj : j = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : 0 ≤ H*(-1-j) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have hh : 0 ≤ H*(j-1) := mul_nonneg (by omega) (by omega)
      nlinarith
  subst j
  simp only [mul_zero, add_zero] at ex ey
  have hi : i = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : 0 ≤ W*(-1-i) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have hh : 0 ≤ W*(i-1) := mul_nonneg (by omega) (by omega)
      nlinarith
  subst i
  exact ⟨by simpa using ex, ey⟩

theorem family_covers (m : ℕ) (x y : ℤ) :
    ∃ c r, Disc (coarseRadius m) (coarseHeight m) c r ∧ dist (grid x y) c ≤ r :=
  disc_covers _ _ x y (by have := coarseRadius_ge m; omega)

theorem family_separated (m : ℕ) {c d : ℂ} {r s : ℝ}
    (hc : Disc (coarseRadius m) (coarseHeight m) c r)
    (hd : Disc (coarseRadius m) (coarseHeight m) d s) (hne : (c, r) ≠ (d, s)) :
    r+s ≤ dist c d :=
  disc_separated (coarseRadius_ge m) (coarseHeight_sq m) hc hd hne

theorem family_periodic (m : ℕ) (i j : ℤ) {c : ℂ} {r : ℝ}
    (hc : Disc (coarseRadius m) (coarseHeight m) c r) :
    Disc (coarseRadius m) (coarseHeight m)
      (c + large (coarseRadius m) (coarseHeight m) i j) r :=
  disc_translate (scale m) (rows m) i j hc

def familyScore : ℕ → ℝ := score (fun m => (fineOrbits m).card) (fun m => (repairOrbits m).card)

/-- The two bounds from the unit-square area comparison for the finite orbit sets. -/
def FamilyCountingEstimates : Prop :=
  CountingEstimates (fun m => (fineOrbits m).card) (fun m => (repairOrbits m).card)


end

end Achievability

end
