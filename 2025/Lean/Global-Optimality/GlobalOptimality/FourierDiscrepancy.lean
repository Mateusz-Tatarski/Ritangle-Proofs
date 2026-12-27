import GlobalOptimality.TorusIntegral
import GlobalOptimality.FourierDecay
import GlobalOptimality.ClassCounts

/-! # Translated closed discs of radius at least 900

The majorant is one on the whole closed disc. Its periodization
therefore dominates the lattice count even at boundary sites.
-/

namespace GlobalOptimality.DiscFourier
open Set MeasureTheory UnitAddTorus

theorem majorant_periodize {t : ℝ} (ht : 1 ≤ t) (z : ℂ) :
    ‖periodize (fun x => (majorant t x : ℂ)) z‖ ≤
      Real.pi * (t + 0.0396)^2 + 2 * Real.pi * 2.028631 * Real.sqrt (t + 0.0396) := by
  have hc : Continuous (fun x => (majorant t x : ℂ)) :=
    Complex.continuous_ofReal.comp (majorant_continuous t)
  have hi : Integrable (fun x => (majorant t x : ℂ)) :=
    (majorant_integrable t).norm.mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp)
  have hs : ∀ x, t+0.0792 < ‖x‖ → (majorant t x : ℂ) = 0 := by
    intro x hx
    exact Complex.ofReal_eq_zero.mpr (not_not.mp fun hn => hx.not_ge (majorant_support hn))
  obtain ⟨F,hF⟩ := periodize_lift hc hs
  have hcoeff : mFourierCoeff F = fun n => coefficient (majorant t) (freq n) :=
    funext (periodize_coefficient hc hi hs hF)
  have h := hasSum_mFourier_series_apply_of_summable
    (hcoeff.symm ▸ majorant_frequency_summable ht : Summable (mFourierCoeff F)) (proj z)
  rw [← hF, ← h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  have hw (n : Freq) : ‖mFourier n (proj z)‖ = 1 := by
    rw [← neg_neg n, wave_eq, norm_wave]
  simp only [norm_smul, hw, mul_one, hcoeff]
  exact majorant_frequency_bound ht

theorem majorant_count (t : ℝ) (c : ℂ) :
    ((discSiteFinset c t).card : ℝ) ≤ ‖periodize (fun x => (majorant t x : ℂ)) (-c)‖ := by
  let f := fun x => (majorant t x : ℂ)
  have hs : ∀ x, t+0.0792 < ‖x‖ → f x = 0 := by
    intro x hx
    exact Complex.ofReal_eq_zero.mpr (not_not.mp fun hn => hx.not_ge (majorant_support hn))
  obtain ⟨N, hN⟩ := exists_nat_gt (t+0.0792+‖-c‖)
  let s := Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N
  have hsum : periodize f (-c) =
      ∑ p ∈ s ∪ discSiteFinset c t, f (-c+shift p) := by
    rw [periodize_sum hs hN.le]
    apply Finset.sum_subset Finset.subset_union_left
    intro p _ hp
    apply hs
    by_contra! hu
    have h := norm_sub_le (-c+shift p) (-c)
    rw [show -c+shift p-(-c)=shift p by abel] at h
    have hn : ‖shift p‖ ≤ N := by linarith
    apply hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h₁ := (Complex.abs_re_le_norm (shift p)).trans hn
    have h₂ := (Complex.abs_im_le_norm (shift p)).trans hn
    simp only [shift, grid, point, abs_le] at h₁ h₂
    exact_mod_cast And.intro h₁ h₂
  rw [hsum]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ p ∈ discSiteFinset c t, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ discSiteFinset c t, (f (-c+shift p)).re := by
      apply Finset.sum_le_sum
      intro p hp
      have h := majorant_ge t (-c+shift p)
      have hz : -c+shift p ∈ Metric.closedBall (0:ℂ) t := by
        rw [Metric.mem_closedBall, dist_zero_right, add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
        exact mem_discSiteFinset.mp hp
      rw [discIndicator, indicator_of_mem hz] at h
      exact h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun p _ _ => majorant_nonneg _ _)

theorem outer_error {R : ℝ} (hR : 900 ≤ R) :
    Real.pi * (R + 0.0396)^2 + 2 * Real.pi * 2.028631 * Real.sqrt (R + 0.0396) ≤
      Real.pi*R^2 + 0.2146*Real.pi*R := by
  have h : 30 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by linarith)
  have hs : Real.sqrt (R+0.0396) ≤ 1.000022 * Real.sqrt R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hsq : 30*Real.sqrt R ≤ R := by nlinarith [Real.sq_sqrt (show 0 ≤ R by linarith)]
  apply le_trans (b := Real.pi * ((R + 0.0396)^2 + 2 * 2.028631 * Real.sqrt (R + 0.0396)))
  · exact le_of_eq (by ring)
  rw [show Real.pi*R^2 + 0.2146*Real.pi*R = Real.pi*(R^2 + 0.2146*R) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hR, hs, hsq]) Real.pi_pos.le

theorem discrepancy {R : ℝ} (hR : 900 ≤ R) :
    SiteCap R (Real.pi*R^2 + 0.2146*Real.pi*R) := by
  intro c
  exact (majorant_count R c).trans
    ((majorant_periodize (by linarith : 1 ≤ R) (-c)).trans (outer_error hR))

end GlobalOptimality.DiscFourier
