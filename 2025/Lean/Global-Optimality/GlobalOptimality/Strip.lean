import GlobalOptimality.Basic

/-! # Lattice points in a rotated strip

A nearest lattice site is within the covering radius of a given point.
If its horizontal error exceeds half a unit, shift by one of the signed
basis vectors. The perpendicular direction is needed only when the first
shift would exceed the vertical allowance.
-/

namespace GlobalOptimality

private theorem shift_positive {s x y c t : ℝ}
    (hs : 1 / 2 ≤ s) (hsq : s ^ 2 = 1 / 2)
    (hw : x ^ 2 + y ^ 2 ≤ s ^ 2) (hv : c ^ 2 + t ^ 2 = 1)
    (hx : 1 / 2 < x) (hc : s ≤ c) :
    (|x - c| ≤ 1 / 2 ∧ |y - t| ≤ s) ∨
    (|x + t| ≤ 1 / 2 ∧ |y - c| ≤ s) ∨
    (|x - t| ≤ 1 / 2 ∧ |y + c| ≤ s) := by
  have hx' : x ≤ s := by nlinarith [sq_nonneg y]
  have hy : -1 / 2 ≤ y ∧ y ≤ 1 / 2 := by
    constructor <;> nlinarith
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg t]
  have ht : -s ≤ t ∧ t ≤ s := by
    constructor <;> nlinarith
  have hsum : c + t ≤ 2 * s ∧ c - t ≤ 2 * s := by
    constructor
    · have h : (c + t) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg (c - t)]
      nlinarith
    · have h : (c - t) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg (c + t)]
      nlinarith
  by_cases h : |y - t| ≤ s
  · exact Or.inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h⟩
  rw [abs_le, not_and_or] at h
  push Not at h
  rcases h with h | h
  · right
    right
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · right
    left
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem horizontal_basis (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ i j : ℤ, ‖u * grid i j‖ = 1 ∧ Real.sqrt (1 / 2) ≤ (u * grid i j).re := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hsq := congrArg (fun z : ℝ => z ^ 2) hu
    change ‖u‖ ^ 2 = 1 ^ 2 at hsq
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hs' := Real.sqrt_nonneg (1 / 2)
  by_cases hre : Real.sqrt (1 / 2) ≤ u.re
  · refine ⟨1, 0, ?_, by simpa [grid, point] using hre⟩
    rw [norm_mul, hu]
    norm_num [grid, point, Complex.norm_def, Complex.normSq_apply]
  by_cases hre' : Real.sqrt (1 / 2) ≤ -u.re
  · refine ⟨-1, 0, ?_, by simpa [grid, point] using hre'⟩
    rw [norm_mul, hu]
    norm_num [grid, point, Complex.norm_def, Complex.normSq_apply]
  by_cases him : Real.sqrt (1 / 2) ≤ u.im
  · refine ⟨0, -1, ?_, ?_⟩
    · rw [norm_mul, hu]
      norm_num [grid, point, Complex.norm_def, Complex.normSq_apply]
    · simpa [grid, point, Complex.mul_re] using him
  · have him' : Real.sqrt (1 / 2) ≤ -u.im := by
      by_contra! hbad
      have hx : u.re ^ 2 < 1 / 2 := by nlinarith
      have hy : u.im ^ 2 < 1 / 2 := by nlinarith
      linarith
    refine ⟨0, 1, ?_, ?_⟩
    · rw [norm_mul, hu]
      norm_num [grid, point, Complex.norm_def, Complex.normSq_apply]
    · simpa [grid, point, Complex.mul_re] using him'

private theorem can_shift (w v : ℂ) (hw : ‖w‖ ≤ Real.sqrt (1 / 2))
    (hv : ‖v‖ = 1) (hc : Real.sqrt (1 / 2) ≤ v.re) :
    ∃ z : ℂ, (z = 0 ∨ z = v ∨ z = v * Complex.I ∨ z = -(v * Complex.I) ∨
      z = -v) ∧ |(w - z).re| ≤ 1 / 2 ∧ |(w - z).im| ≤ Real.sqrt (1 / 2) := by
  let s := Real.sqrt (1 / 2)
  have hs : 1 / 2 ≤ s := by
    dsimp [s]
    nlinarith [Real.sqrt_nonneg (1 / 2), Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have hsq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hw' : w.re ^ 2 + w.im ^ 2 ≤ s ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    change _ ≤ s ^ 2 at h
    nlinarith
  have hv' : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  by_cases hx : |w.re| ≤ 1 / 2
  · refine ⟨0, Or.inl rfl, ?_, ?_⟩
    · simpa using hx
    · rw [sub_zero]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg w.re]
  rw [abs_le, not_and_or] at hx
  push Not at hx
  rcases hx with hx | hx
  · have h := shift_positive hs hsq
      (show (-w.re) ^ 2 + (-w.im) ^ 2 ≤ s ^ 2 by simpa using hw') hv'
      (show 1 / 2 < -w.re by linarith) hc
    rcases h with h | h | h
    case' inl => refine ⟨-v, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
    case' inr.inl => refine ⟨-(v * Complex.I), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    case' inr.inr => refine ⟨v * Complex.I, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    all_goals
      simp only [abs_le] at h
      dsimp [s] at h
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, abs_le]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub]
      constructor <;> constructor <;> linarith
  · have h := shift_positive hs hsq hw' hv' hx hc
    rcases h with h | h | h
    case' inl => exact ⟨v, Or.inr (Or.inl rfl), h⟩
    case' inr.inl => refine ⟨v * Complex.I, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    case' inr.inr => refine ⟨-(v * Complex.I), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩

    all_goals
      simp only [abs_le] at h
      dsimp [s] at h
      simp only [Complex.sub_re, Complex.sub_im, abs_le]
      try simp only [Complex.neg_re, Complex.neg_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub]
      constructor <;> constructor <;> linarith

/-- Every translated and rotated square lattice has a point in the closed
rectangle of half-width 1/2 and half-height √(1/2) about the origin. -/
theorem exists_grid_in_strip (p u : ℂ) (hu : ‖u‖ = 1) :
    ∃ a b : ℤ, |(u * (grid a b - p)).re| ≤ 1 / 2 ∧
      |(u * (grid a b - p)).im| ≤ Real.sqrt (1 / 2) := by
  obtain ⟨a, b, h⟩ := exists_grid_near p
  obtain ⟨i, j, hv, hc⟩ := horizontal_basis u hu
  have hw : ‖u * (grid a b - p)‖ ≤ Real.sqrt (1 / 2) := by
    rw [norm_mul, hu, one_mul, ← dist_eq_norm, dist_comm]
    exact h
  obtain ⟨z, hz, hb⟩ := can_shift _ _ hw hv hc
  have hshift : ∃ m n : ℤ, z = u * grid m n := by
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by rw [show grid 0 0 = 0 by apply Complex.ext <;> simp [grid, point], mul_zero]⟩
    · exact ⟨i, j, rfl⟩
    · refine ⟨-j, i, ?_⟩
      rw [mul_assoc]
      congr 1
      apply Complex.ext <;> simp [grid, point, Complex.mul_re, Complex.mul_im]
    · refine ⟨j, -i, ?_⟩
      rw [mul_assoc, ← mul_neg]
      congr 1
      apply Complex.ext <;> simp [grid, point, Complex.mul_re, Complex.mul_im]
    · refine ⟨-i, -j, ?_⟩
      rw [← mul_neg]
      congr 1
  obtain ⟨m, n, rfl⟩ := hshift
  have he : u * (grid a b - p) - u * grid m n = u * (grid (a - m) (b - n) - p) := by
    rw [← mul_sub]
    congr 1
    apply Complex.ext <;> simp [grid, point] <;> ring
  rw [he] at hb
  exact ⟨a - m, b - n, hb⟩

end GlobalOptimality

