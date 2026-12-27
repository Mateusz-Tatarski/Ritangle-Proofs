import GlobalOptimality.PreliminaryPacking

/-! # The eight-sector comparison

For all classes except four sites, the preliminary upper bounds on
the large radius suffice before the sector estimate is needed.
-/

namespace GlobalOptimality
namespace Classes

variable {A : Arrangement} (C : Classes A)

theorem gap_packing {b g : ℝ} (hR : 75 ≤ C.R) (hb : 0.707 ≤ b) (hb' : b ≤ 1.7)
    (hs : b ≤ C.s) (hg : 0 ≤ g) (hg' : g ≤ b)
    (h : (75+g)^2+(b+0.708)^2 ≤ (75+b)^2) :
    2*Real.sqrt 3*(C.R+g)^2*C.K ≤ 1 := by
  apply A.large_packing C.hR hg
  intro d e hd he hne
  have hh := A.strip_gap hR hb hb' (fun i => hs.trans (C.radius_min ⟨i,0,0⟩)) hd he hne
  have hg₁ : (C.R+g)^2+(b+0.708)^2 ≤ (C.R+b)^2 := by
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hg')]
  nlinarith [dist_nonneg (x := d.position) (y := e.position)]

/-- The scalar comparison after eliminating the middle density. -/
theorem sector_test {k g L U m c : ℝ} (disc : BoundedCounts) (hs : bound ≤ A.score)
    (hk : SiteCap C.s k) (hr : C.r^2 < 9.5) (hR : 75 ≤ C.R) (hR' : C.R < 900)
    (hpack : 2*Real.sqrt 3*(C.R+g)^2*C.K ≤ 1)
    (hL : L ≤ C.R) (hU : C.R ≤ U)
    (hsmall : (m*C.R+c)*C.K ≤ (32-k)*C.S)
    (h₁ : 3.141593*L^2+0.54*L-32-(1-32/322.23)*3.464101*(L+g)^2 < m*L+c)
    (h₂ : 3.141593*U^2+0.54*U-32-(1-32/322.23)*3.464101*(U+g)^2 < m*U+c) :
    False := by
  have hn : SiteCap C.r 32 := by
    intro z
    exact_mod_cast MeshCount.card_le_32 (c := z) hr
  have hN := disc.small hR hR'
  have hc := C.coverage hk hn hN
  have hd : C.S+C.J+C.K ≤ 1/322.23 := by
    rw [C.total,A.discDensity_eq,one_div]
    exact inv_anti₀ (by norm_num) (bound_gt.le.trans hs)
  have hK := C.nonneg.2.2
  have hsqrt : 3.464101 ≤ 2*Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hp : 3.464101*(C.R+g)^2*C.K ≤ 1 := by
    refine le_trans ?_ hpack
    gcongr
  have hK' : 0 < C.K := by
    by_contra! hn
    have h := le_antisymm hn hK
    rw [h] at hc hsmall
    linarith
  have h₃ : 3.141593*C.R^2+0.54*C.R-32-(1-32/322.23)*3.464101*(C.R+g)^2 < m*C.R+c := by
    let f (x : ℝ) := 3.141593*x^2+0.54*x-32-(1-32/322.23)*3.464101*(x+g)^2-m*x-c
    have he : (U-L)*f C.R = (U-C.R)*f L + (C.R-L)*f U -
        (3.141593-(1-32/322.23)*3.464101)*(U-L)*(C.R-L)*(U-C.R) := by
      unfold f
      ring
    by_cases h : L = U
    · rw [show C.R = L by linarith]
      exact h₁
    have h₄ : 0 < U-L := sub_pos.mpr (lt_of_le_of_ne (hL.trans hU) h)
    have h₅ : f L < 0 := by unfold f; linarith
    have h₆ : f U < 0 := by unfold f; linarith
    have h₇ : 0 ≤ (3.141593-(1-32/322.23)*3.464101)*(U-L)*(C.R-L)*(U-C.R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₄.le) (sub_nonneg.mpr hL))
        (sub_nonneg.mpr hU)
    have h₈ : f C.R < 0 := by
      apply neg_of_mul_neg_right _ h₄.le
      rw [he]
      have h₉ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hU) h₅.le
      have h₁₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hL) h₆.le
      rcases hL.eq_or_lt with h | h
      · linarith [mul_neg_of_pos_of_neg (show 0 < U-C.R by linarith) h₅]
      · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) h₆]
    unfold f at h₈
    linarith
  linarith only [hc,hd,hsmall,mul_lt_mul_of_pos_right h₃ hK',
    mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 1-32/322.23 by norm_num),
    mul_nonneg (sq_nonneg C.R) hK]

end Classes

namespace Candidate

variable {A : Arrangement} (C : Candidate A)

/-- The only class needing the eight-sector count has cap four. -/
def SectorCount : Prop :=
  150 < C.classes.R → C.classes.s < 1 → C.classes.r^2 < 9.5 →
    4*(0.55*C.classes.R-8)/7*C.classes.K ≤ C.classes.S

theorem sector_exclusion (disc : BoundedCounts) (hs : bound ≤ A.score) (h : C.StraightBounds)
    (hR : C.classes.R < 460) (hcount : C.SectorCount) : 9.5 ≤ C.classes.r^2 := by
  by_contra! hr
  have h₀ := C.radius_lower
  have hp := C.classes.nonneg.1
  have hs' := C.classes.hs
  by_cases h₁ : C.classes.s < 1
  · have hpack := C.classes.gap_packing h₀ (b := 0.707) (g := 0.69)
      le_rfl (by norm_num) (C.s_lower h.minimum C.smallest) (by norm_num) (by norm_num) (by norm_num)
    by_cases h₁₅₀ : C.classes.R ≤ 150
    · exact C.classes.sector_test disc hs (SiteCap.small h₁) hr h₀ h.upper hpack h₀ h₁₅₀
        (m := 0) (c := 0) (by linarith) (by norm_num) (by norm_num)
    exact C.classes.sector_test disc hs (SiteCap.small h₁) hr h₀ h.upper hpack
      (le_of_not_ge h₁₅₀) hR.le (m := 8.8) (c := -128)
      (by linarith [hcount (lt_of_not_ge h₁₅₀) h₁ hr]) (by norm_num) (by norm_num)
  have hU : C.classes.R ≤ 235 := le_of_not_ge fun hu =>
    h₁ (h.from235 hu (by nlinarith [C.classes.hs']))
  by_cases h₂ : C.classes.s < 1.118
  · have hk : SiteCap C.classes.s 5 := fun _ => by
      exact_mod_cast MeshCount.card_le_5 (by nlinarith [hs'])
    exact C.classes.sector_test disc hs hk hr h₀ h.upper
      (C.classes.gap_packing h₀ (b := 1) (g := 0.98) (by norm_num) (by norm_num)
        (le_of_not_gt h₁) (by norm_num) (by norm_num) (by norm_num))
      h₀ hU (m := 0) (c := 0) (by linarith) (by norm_num) (by norm_num)
  by_cases h₃ : C.classes.s < 1.25
  · have hk : SiteCap C.classes.s 6 := fun _ => by
      exact_mod_cast MeshCount.card_le_6 (by nlinarith [hs'])
    exact C.classes.sector_test disc hs hk hr h₀ h.upper
      (C.classes.gap_packing h₀ (b := 1.118) (g := 1.095) (by norm_num) (by norm_num)
        (le_of_not_gt h₂) (by norm_num) (by norm_num) (by norm_num))
      h₀ hU (m := 0) (c := 0) (by linarith) (by norm_num) (by norm_num)
  have hU' : C.classes.R ≤ 135 := le_of_not_ge fun hu => h₃ (h.from135 hu)
  by_cases h₄ : C.classes.s < 1.408
  · have hk : SiteCap C.classes.s 7 := fun _ => by
      exact_mod_cast MeshCount.card_le_7 (by nlinarith [hs'])
    exact C.classes.sector_test disc hs hk hr h₀ h.upper
      (C.classes.gap_packing h₀ (b := 1.25) (g := 1.22) (by norm_num) (by norm_num)
        (le_of_not_gt h₃) (by norm_num) (by norm_num) (by norm_num))
      h₀ hU' (m := 0) (c := 0) (by linarith) (by norm_num) (by norm_num)
  have hU'' : C.classes.R ≤ 95 := le_of_not_ge fun hu => h₄ (h.from95 hu)
  have hk : SiteCap C.classes.s 9 := fun _ => by
    exact_mod_cast MeshCount.card_le_9 (by nlinarith [hs',h.start])
  exact C.classes.sector_test disc hs hk hr h₀ h.upper
    (C.classes.gap_packing h₀ (b := 1.408) (g := 1.375) (by norm_num) (by norm_num)
      (le_of_not_gt h₄) (by norm_num) (by norm_num) (by norm_num))
    h₀ hU'' (m := 0) (c := 0) (by linarith) (by norm_num) (by norm_num)

end Candidate
end GlobalOptimality
