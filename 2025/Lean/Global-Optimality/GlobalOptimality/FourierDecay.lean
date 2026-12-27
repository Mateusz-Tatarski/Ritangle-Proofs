import GlobalOptimality.Periodization
import GlobalOptimality.FourierKernel
import GlobalOptimality.FourierWeights

/-! # Fourier coefficients of the smoothed disc on the integer grid -/

namespace GlobalOptimality.DiscFourier
open MeasureTheory Metric

noncomputable section

def freqPair : Freq ≃ ℤ × ℤ where
  toFun n := (n 0, n 1)
  invFun p := ![p.1,p.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv p := by rfl

theorem freq_norm {n : Freq} (hn : n ≠ 0) : 1 ≤ ‖freq n‖ := by
  have h : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra! he
    exact hn (by funext i; fin_cases i; exact he.1; exact he.2)
  have hsq : (1 : ℤ) ≤ (n 0)^2 + (n 1)^2 := by
    rcases h with h | h
    · have : 0 < (n 0)^2 := sq_pos_of_ne_zero h
      linarith [sq_nonneg (n 1)]
    · have : 0 < (n 1)^2 := sq_pos_of_ne_zero h
      linarith [sq_nonneg (n 0)]
  have hsq' : (1 : ℝ) ≤ (n 0 : ℝ)^2 + (n 1 : ℝ)^2 := by exact_mod_cast hsq
  have hf := Complex.sq_norm (freq n)
  rw [Complex.normSq_apply] at hf
  change ‖freq n‖^2 = (n 0 : ℝ) * n 0 + (n 1 : ℝ) * n 1 at hf
  nlinarith [norm_nonneg (freq n)]

theorem coefficient_decay {t : ℝ} (ht : 1 ≤ t) {n : Freq} (hn : n ≠ 0) :
    ‖coefficient (majorant t) (freq n)‖ ≤
      (0.321 * Real.sqrt (t+0.0396)) * frequencyWeight (freqPair n) := by
  have h := disk_decay (t := t+0.0396) (by linarith) (freq_norm hn)
  have hp : 0 < ‖freq n‖ := lt_of_lt_of_le zero_lt_one (freq_norm hn)
  have he : ‖freq n‖^(3/2 : ℝ) = ‖freq n‖ * Real.sqrt ‖freq n‖ := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hp, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hfreq : (n 0 : ℂ) + (n 1 : ℂ) * Complex.I = freq n := by
    apply Complex.ext <;> simp [freq, grid, point]
  rw [majorant_coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change _ ≤ _ * frequencyWeight (n 0,n 1)
  rw [frequencyWeight_eq, hfreq, he]
  have h := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sinc (Real.pi * side * (freq n).re)^2 *
    Real.sinc (Real.pi * side * (freq n).im)^2 by positivity)
  apply h.trans_eq
  change Real.sinc (Real.pi * (width : ℝ) * n 0)^2 *
    Real.sinc (Real.pi * (width : ℝ) * n 1)^2 * _ = _
  ring

theorem coefficient_zero {t : ℝ} (ht : 0 ≤ t) :
    coefficient (majorant t) (freq 0) = ((Real.pi*(t+0.0396)^2 : ℝ) : ℂ) := by
  have hf : freq 0 = 0 := by apply Complex.ext <;> simp [freq, grid, point]
  rw [hf, majorant_coefficient]
  simp [Real.sinc_zero, diskCoefficient, wave]
  rw [Measure.real, Achievability.metric_closedBall_area _ (show 0 ≤ t + 0.0396 by linarith),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rfl

theorem majorant_frequency_summable {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun n => coefficient (majorant t) (freq n)) := by
  have hsum := (freqPair.summable_iff.mpr frequency_summable).mul_left
    (0.321*Real.sqrt (t+0.0396))
  apply hsum.of_norm_bounded_eventually
  have hne : ∀ᶠ n in Filter.cofinite, n ≠ (0 : Freq) := by
    exact Filter.eventually_cofinite.mpr (by simp)
  filter_upwards [hne] with n hn
  exact coefficient_decay ht hn

theorem majorant_frequency_bound {t : ℝ} (ht : 1 ≤ t) :
    (∑' n, ‖coefficient (majorant t) (freq n)‖) ≤
      Real.pi * (t + 0.0396)^2 + 2 * Real.pi * 2.028631 * Real.sqrt (t + 0.0396) := by
  let D := Real.pi * (t+0.0396)^2
  let B := 0.321*Real.sqrt (t+0.0396)
  let f (n : Freq) : ℝ := if n = 0 then D else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := {0}) (by simp [f])
  have hsum : Summable (fun n => B * frequencyWeight (freqPair n)) :=
    (freqPair.summable_iff.mpr frequency_summable).mul_left B
  have hterm (n : Freq) : ‖coefficient (majorant t) (freq n)‖ ≤
      f n + B * frequencyWeight (freqPair n) := by
    by_cases hn : n = 0
    · subst n
      rw [coefficient_zero (by linarith), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (frequency_nonneg _))
    · exact (coefficient_decay ht hn).trans (by simp [f, hn, B])
  apply ((majorant_frequency_summable ht).norm.tsum_le_tsum hterm (hf.add hsum)).trans
  rw [hf.tsum_add hsum, tsum_eq_single 0 (by simp [f]), tsum_mul_left]
  change D + B * (∑' n, frequencyWeight (freqPair n)) ≤ _
  rw [freqPair.tsum_eq]
  have h := mul_le_mul_of_nonneg_right full_coefficient_bound
    (Real.sqrt_nonneg (t+0.0396))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  unfold B D
  linarith

end
end GlobalOptimality.DiscFourier
