import GlobalOptimality.Strip
import GlobalOptimality.PowerFace
import GlobalOptimality.FinalDensity.Certificates

/-! # A lower bound on the gap between two large discs

For R ≥ 200 a single lattice site in the strip of width one between
the centres suffices. First use a site above the two large discs if
the gap is at most one. Then use a site near their midpoint to estimate
the radius of the packing after increasing all large discs.
-/

namespace GlobalOptimality

private theorem vertical_bound {R D H : ℝ} (hr : 200 ≤ R) (hd : R ≤ D)
    (hd' : D ≤ R + 1/2) (hh : 0 ≤ H) (he : H^2 = R^2 - (D-1/2)^2) :
    D^2 + (H + 2.124)^2 < (R + 0.707)^2 := by
  have h₁ : H^2 ≤ R := by
    nlinarith [sq_nonneg (D-R), mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ 2*R-1 by linarith)]
  have h₂ : 14*H ≤ R := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ R-196 by linarith)]
  nlinarith

private theorem outside_pair {R D x y H : ℝ} (hr : 200 ≤ R) (hd : R ≤ D)
    (hx : |x| ≤ 1/2) (hy : H < y) (hh : 0 ≤ H) (hs : R^2 ≤ (D-1/2)^2 + H^2) :
    R^2 < (x+D)^2 + y^2 ∧ R^2 < (x-D)^2 + y^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  -- The horizontal coordinate in this formula is measured from the midpoint.
  have h₁ : (D-1/2)^2 ≤ (x+D)^2 := by nlinarith
  have h₂ : (D-1/2)^2 ≤ (x-D)^2 := by nlinarith
  have hh' : H^2 < y^2 := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem strip_site {c e : ℂ} (hne : c ≠ e) (t : ℝ) :
    ∃ i j : ℤ, let z := normalFrame c e (grid i j)
      |z.re - dist c e / 2| ≤ 1/2 ∧ |z.im - t| ≤ Real.sqrt (1/2) := by
  let u := normalRotation c e
  have hu : ‖u‖ = 1 := normalRotation_norm hne
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  let p := c + u⁻¹ * point (dist c e/2) t
  obtain ⟨i,j,hx,hy⟩ := exists_grid_in_strip p u hu
  have he : u * (grid i j - p) = normalFrame c e (grid i j) - point (dist c e/2) t := by
    change _ = u * (grid i j - c) - _
    rw [show grid i j - p = grid i j - c - u⁻¹ * point (dist c e/2) t by dsimp [p]; ring,
      mul_sub, ← mul_assoc, mul_inv_cancel₀ hu', one_mul]
  rw [he] at hx hy
  exact ⟨i,j,hx,hy⟩

theorem near_owner {A : Arrangement} {d e : DiscAddress A} {R : ℝ}
    (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) (hr : 75 ≤ R)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1.7) (hsmall : ∀ i, b ≤ A.radius i)
    (t : ℝ) (ht : 0 ≤ t) (D : ℝ) (hD : dist d.position e.position = 2*D)
    (hout : ∀ x y : ℝ, |x| ≤ 1/2 → |y-t| ≤ Real.sqrt (1/2) →
      R^2 < (x+D)^2 + y^2 ∧ R^2 < (x-D)^2 + y^2) :
    (R+b)^2 ≤ D^2 + (t+0.708+b)^2 := by
  have hsep := DiscAddress.separation hne
  rw [hd,he,hD] at hsep
  have hd' : R ≤ D := by linarith
  have hne' : d.position ≠ e.position := by
    intro h
    rw [h,dist_self] at hD
    linarith
  let f := normalFrame d.position e.position
  have hf : ∀ a b, dist (f a) (f b) = dist a b := normalFrame_dist hne'
  have hfd : f d.position = 0 := normalFrame_center _ _
  have hfe : f e.position = point (2*D) 0 := by
    rw [← hD]
    exact normalFrame_other hne'
  obtain ⟨i,j, hx,hy⟩ := strip_site hne' t
  let z := grid i j
  change |(f z).re - dist d.position e.position / 2| ≤ 1/2 at hx
  rw [hD, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hx
  change |(f z).im - t| ≤ Real.sqrt (1/2) at hy
  have ho := hout _ _ hx hy
  obtain ⟨a,ha⟩ := A.covered_by_address i j
  change dist z a.position ≤ a.size at ha
  have hnot : a ≠ d := by
    intro h
    rw [h, hd, ← hf, hfd] at ha
    have hsq := pow_le_pow_left₀ dist_nonneg ha 2
    rw [dist_sq_coordinates] at hsq
    simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hsq
    nlinarith [ho.1]
  have hnot' : a ≠ e := by
    intro h
    rw [h, he, ← hf, hfe] at ha
    have hsq := pow_le_pow_left₀ dist_nonneg ha 2
    rw [dist_sq_coordinates] at hsq
    change ((f z).re-2*D)^2 + ((f z).im-0)^2 ≤ R^2 at hsq
    nlinarith [ho.2]
  obtain ⟨w, hw, hwz⟩ := shrink_toward a.position z hb
    (hsmall a.index) (le_refl 0) (by rw [add_zero]; exact ha)
  rw [add_zero, ← hf, dist_comm] at hwz
  have h₁ := shrink_preserves_separation (DiscAddress.separation hnot) hw
    (show dist d.position d.position ≤ d.size - d.size by simp)
  have h₂ := shrink_preserves_separation (DiscAddress.separation hnot') hw
    (show dist e.position e.position ≤ e.size - e.size by simp)
  rw [hd, ← hf, hfd] at h₁
  rw [he, ← hf, hfe] at h₂
  have hs₁ := pow_le_pow_left₀ (show 0 ≤ b + R by linarith) h₁ 2
  have hs₂ := pow_le_pow_left₀ (show 0 ≤ b + R by linarith) h₂ 2
  rw [dist_sq_coordinates] at hs₁ hs₂
  change (b+R)^2 ≤ ((f w).re-0)^2 + ((f w).im-0)^2 at hs₁
  change (b+R)^2 ≤ ((f w).re-2*D)^2 + ((f w).im-0)^2 at hs₂
  have hz := pow_le_pow_left₀ dist_nonneg hwz 2
  rw [dist_sq_coordinates] at hz
  have hdx : |(f w).re - (f z).re| ≤ b := by
    rw [abs_le]
    constructor <;> nlinarith only [hz,hb,sq_nonneg ((f w).im - (f z).im)]
  have hdy : |(f w).im - (f z).im| ≤ b := by
    rw [abs_le]
    constructor <;> nlinarith only [hz,hb,sq_nonneg ((f w).re - (f z).re)]
  have hroot : Real.sqrt (1/2) < 0.708 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  have hwy : (f w).im^2 ≤ (t+0.708+b)^2 := by
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
    obtain ⟨hw₁,hw₂⟩ := abs_le.mp hdy
    nlinarith only [ht, hroot, hy₁,hy₂,hw₁,hw₂,hb]
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hdx
  by_cases hw' : (f w).re ≤ D
  · have hwx : (f w).re^2 ≤ D^2 := by nlinarith only [hw', hw₁, hx₁, hd', hr,hb']
    linarith only [hs₁, hwx, hwy]
  · have hwx : ((f w).re-2*D)^2 ≤ D^2 := by nlinarith only [hw', hw₂, hx₂, hd', hr,hb']
    linarith only [hs₂, hwx, hwy]

theorem Arrangement.large_gap (A : Arrangement) {R : ℝ} (hr : 200 ≤ R)
    (hsmall : ∀ i, 0.707 ≤ A.radius i) {d e : DiscAddress A}
    (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) :
    (R+0.707)^2 ≤ (dist d.position e.position / 2)^2 + 1.415^2 := by
  let D := dist d.position e.position / 2
  have hD : dist d.position e.position = 2*D := by dsimp [D]; ring
  have hsep := DiscAddress.separation hne
  rw [hd, he, hD] at hsep
  have hd' : R ≤ D := by linarith
  have hfar : R + 1/2 < D := by
    by_contra! hnear
    let H := Real.sqrt (R^2 - (D-1/2)^2)
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    have hsq : H^2 = R^2 - (D-1/2)^2 := Real.sq_sqrt (by nlinarith)
    have h := near_owner hd he hne (by linarith) (by norm_num) (by norm_num)
      hsmall (H+0.708) (by linarith) D hD (by
      intro x y hx hy
      have hroot : Real.sqrt (1/2) < 0.708 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
      have hy' : H < y := by linarith [(abs_le.mp hy).1]
      exact outside_pair hr hd' hx hy' hH (by linarith))
    linarith [vertical_bound hr hd' hnear hH hsq]
  have h := near_owner hd he hne (by linarith) (by norm_num) (by norm_num)
    hsmall 0 le_rfl D hD (by
    intro x y hx _
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    constructor <;> nlinarith [sq_nonneg y])
  change _ ≤ D^2 + _
  linarith only [h]

theorem Arrangement.final_clearance (A : Arrangement) {R : ℝ}
    (hsmall : ∀ i, 0.707 ≤ A.radius i) (b : FinalDensity.Band)
    (hb : b ∈ FinalDensity.bands) (hR : b.Contains R)
    (d e : DiscAddress A) (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) :
    2 * (R + (b.gap : ℝ)/1000) ≤ dist d.position e.position := by
  have h : 200 ≤ R ∧ ((b.gap : ℝ) = 701 ∨ 300 ≤ R ∧ (b.gap : ℝ) = 702) := by
    simp only [FinalDensity.bands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [FinalDensity.Band.Contains, FinalDensity.band200] at hR ⊢
      exact hR.1
    · norm_num [FinalDensity.Band.Contains, FinalDensity.band300] at hR ⊢
      exact ⟨by linarith [hR.1], hR.1⟩
    · norm_num [FinalDensity.Band.Contains, FinalDensity.band330] at hR ⊢
      exact ⟨by linarith [hR.1], by linarith [hR.1]⟩
    · norm_num [FinalDensity.Band.Contains, FinalDensity.band340] at hR ⊢
      exact ⟨by linarith [hR.1], by linarith [hR.1]⟩
  have hgap := A.large_gap h.1 hsmall hd he hne
  have hpos : 0 ≤ dist d.position e.position := dist_nonneg
  rcases h.2 with hg | ⟨hR', hg⟩ <;> rw [hg] <;> nlinarith [h.1]

end GlobalOptimality
