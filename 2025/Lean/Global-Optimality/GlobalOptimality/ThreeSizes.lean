import GlobalOptimality.SixSites
import GlobalOptimality.Counts
import GlobalOptimality.EqualPacking
import GlobalOptimality.LowerBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Three distinct radii

Use the equal-radius packing bound on the largest discs and the unit-tile
estimate for their site counts. The other discs have a uniform site cap
if all are below a prescribed threshold.
-/

namespace GlobalOptimality

open Finset

/-- A radius below 1.7 spans at most four lattice coordinates in either
direction. The box bound suffices for the two-size exclusion. -/
theorem card_le_16 {c : ℂ} {r : ℝ} (hr : r < 1.7) :
    (discSiteFinset c r).card ≤ 16 := by
  let box (x : ℝ) := Icc ⌈x - 1.7⌉ (⌈x - 1.7⌉ + 3)
  have hbox (x : ℝ) (n : ℤ) (hx : |(n : ℝ) - x| < 1.7) : n ∈ box x := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    have h₁ : ⌈x - 1.7⌉ ≤ n := Int.ceil_le.mpr (by linarith)
    have h₂ : n < ⌈x - 1.7⌉ + 4 := by
      exact_mod_cast (show (n : ℝ) < (⌈x - 1.7⌉ : ℤ) + 4 by
        linarith [Int.le_ceil (x - 1.7)])
    exact mem_Icc.mpr ⟨h₁, by omega⟩
  have hsub : discSiteFinset c r ⊆ box c.re ×ˢ box c.im := by
    intro p hp
    have hd := (mem_discSiteFinset.mp hp).trans_lt hr
    have hs := pow_lt_pow_left₀ hd dist_nonneg (by decide : 2 ≠ 0)
    rw [dist_sq_coordinates] at hs
    change ((p.1 : ℝ) - c.re)^2 + ((p.2 : ℝ) - c.im)^2 < 1.7^2 at hs
    refine mem_product.mpr ⟨hbox _ _ ?_, hbox _ _ ?_⟩
    · by_contra! hn
      nlinarith [sq_abs ((p.1 : ℝ) - c.re), sq_nonneg ((p.2 : ℝ) - c.im)]
    · by_contra! hn
      nlinarith [sq_abs ((p.2 : ℝ) - c.im), sq_nonneg ((p.1 : ℝ) - c.re)]
  apply (card_le_card hsub).trans
  rw [card_product]
  have hcard (x : ℝ) : (box x).card = 4 := by
    unfold box
    rw [Int.card_Icc]
    omega
  rw [hcard, hcard]

private theorem packing_fraction_bounds :
    1 - 30 / 322 ≤ Real.pi / (2 * Real.sqrt 3) ∧ Real.pi / (2 * Real.sqrt 3) ≤ 0.907 := by
  have h : 0 < 2 * Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hlo : 1.732 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : Real.sqrt 3 < 1.7321 := by nlinarith
  constructor
  · apply (le_div_iff₀ h).mpr
    linarith [Real.pi_gt_d4]
  · apply (div_le_iff₀ h).mpr
    linarith [Real.pi_lt_d4]

private theorem density_bound (A : Arrangement) (hscore : bound ≤ A.score) :
    A.discDensity ≤ 1 / 322 := by
  have h := packing_fraction_bounds
  have hden : 0 < 1 - Real.pi / (2 * Real.sqrt 3) := by linarith
  have hbound : 322 ≤ bound := by
    unfold bound
    apply (le_div_iff₀ hden).mpr
    linarith
  rw [A.discDensity_eq, one_div]
  exact inv_anti₀ (by norm_num) (hbound.trans hscore)

/-- If every smaller disc holds at most k sites, charge that cap to all
orbits and the enlarged area of the largest discs to their own class. -/
private theorem Arrangement.excludes_small_caps (A : Arrangement) (hscore : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (T : ℝ) (hT : 0 < T) (hR : T ≤ A.radius i)
    (k : ℕ) (hcut : (k : ℝ) * (1 / 322) + (1 + 0.708 / T)^2 * 0.907 < 1)
    (hcap : ∀ j, A.radius j < A.radius i → ∀ c, (discSiteFinset c (A.radius j)).card ≤ k) :
    False := by
  classical
  let J := univ.filter fun j => A.radius j = A.radius i
  let K (j : Fin A.orbitCount) := if j ∈ J then
    ⌊Real.pi * (A.radius j + Real.sqrt (1 / 2)) ^ 2⌋₊ else k
  have hj (j : Fin A.orbitCount) (h : j ∈ J) : A.radius j = A.radius i :=
    (mem_filter.mp h).2
  have hsmall (j : Fin A.orbitCount) (h : j ∉ J) : A.radius j < A.radius i :=
    lt_of_le_of_ne (hmax j) fun he => h (mem_filter.mpr ⟨mem_univ _, he⟩)
  have hcov := A.coverage_three_classes ∅ J (by simp) K k 0 ((1 + 0.708 / T)^2)
    (by
      intro j g
      dsimp [K]
      split
      · exact Nat.le_floor (discSiteFinset_card_le_tile_area _ (A.radius_pos j).le)
      · exact hcap j (hsmall j (by assumption)) _)
    (by simp)
    (by
      intro j hm
      dsimp [K]
      rw [ite_eq_left hm]
      have hl := Nat.floor_le (show 0 ≤ Real.pi * (A.radius j + Real.sqrt (1 / 2)) ^ 2 by positivity)
      have hr := hR.trans_eq (hj j hm).symm
      have hpos := hT.trans_le hr
      have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.708) hT hr
      have hs : Real.sqrt (1/2) ≤ 0.708 := by apply Real.sqrt_le_iff.mpr; norm_num
      have hprod : A.radius j + Real.sqrt (1/2) ≤ (1 + 0.708 / T) * A.radius j := by
        linarith [mul_le_mul_of_nonneg_right h hpos.le, div_mul_cancel₀ (0.708:ℝ) hpos.ne']
      apply hl.trans
      rw [mul_comm _ (Real.pi * _), mul_assoc, ← mul_pow, mul_comm (A.radius j)]
      apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod 2) Real.pi_pos.le)
    (by
      intro j _ hm
      simp [K, hm])
  rw [zero_mul, add_zero] at hcov
  have harea := A.equal_radius_areaFraction J (A.radius_pos i) hj
  have h₁ := mul_le_mul_of_nonneg_left (density_bound A hscore) (Nat.cast_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_left (harea.trans packing_fraction_bounds.2)
    (sq_nonneg (1 + 0.708 / T))
  linarith only [hcov, hcut, h₁, h₂]

/-- The 28-site estimate and the unit-tile bound already suffice at radius 215. -/
theorem Arrangement.exists_middle_radius (A : Arrangement) (hscore : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 215 ≤ A.radius i) :
    ∃ j, 17 / 2 ≤ A.radius j ^ 2 ∧ A.radius j < A.radius i := by
  by_contra! hbad
  apply A.excludes_small_caps hscore i hmax 215 (by norm_num) hR 28 (by norm_num)
  intro j hj c
  exact card_le_28 (lt_of_not_ge fun h => (hbad j h).not_gt hj)

/-- Already at radius 75, the small disc forced by the chord argument
cannot be the only size other than the largest one. -/
theorem Arrangement.three_sizes (A : Arrangement) (hscore : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 75 ≤ A.radius i) :
    ∃ j k, A.radius j < 1.7 ∧ A.radius j < A.radius k ∧ A.radius k < A.radius i := by
  obtain ⟨j, hj⟩ := A.small_radius ⟨i, 0, 0⟩ hR
  refine ⟨j, ?_⟩
  by_contra! hbad
  apply A.excludes_small_caps hscore i hmax 75 (by norm_num) hR 16 (by norm_num)
  intro k hk c
  have hle : A.radius k ≤ A.radius j := le_of_not_gt fun h => (hbad k hj h).not_gt hk
  exact card_le_16 (hle.trans_lt hj)

/-- A sharp-score candidate of radius at least 215 has the three
ordered sizes with the middle size above the 28-site threshold. -/
theorem Arrangement.three_sizes_with_middle (A : Arrangement) (hscore : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 215 ≤ A.radius i) :
    ∃ j k, A.radius j < 1.7 ∧ A.radius j < A.radius k ∧
      17 / 2 ≤ A.radius k ^ 2 ∧ A.radius k < A.radius i := by
  obtain ⟨j, hj⟩ := A.small_radius ⟨i, 0, 0⟩ (by change 75 ≤ A.radius i; linarith)
  obtain ⟨k, hk, hki⟩ := A.exists_middle_radius hscore i hmax hR
  have h : 1.7 < A.radius k := by nlinarith [A.radius_pos k]
  exact ⟨j, k, hj, hj.trans h, hk, hki⟩

/-- All three radii actually occur among the disc representatives. -/
theorem Arrangement.sizes_card_eq_three (A : Arrangement) (hscore : bound ≤ A.score)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 75 ≤ A.radius i) :
    (univ.image A.radius).card = 3 := by
  classical
  obtain ⟨j, k, _, hjk, hki⟩ := A.three_sizes hscore i hmax hR
  have hsub : {A.radius j, A.radius k, A.radius i} ⊆ univ.image A.radius := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image_of_mem _ (mem_univ j)
    · exact mem_image_of_mem _ (mem_univ k)
    · exact mem_image_of_mem _ (mem_univ i)
  have h := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hjk.ne, (hjk.trans hki).ne]),
    card_insert_of_notMem (by simp [hki.ne]), card_singleton] at h
  exact le_antisymm ((card_le_card (show univ.image A.radius ⊆ A.sizes by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact A.radius_mem a)).trans A.sizes_card) h

end GlobalOptimality

